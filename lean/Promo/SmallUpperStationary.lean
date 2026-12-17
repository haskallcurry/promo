import Promo.SmallUpper
import Promo.Shortcuts

namespace Promo.SmallUpper

private structure FlatState where
  writes : TapeLog
  head : Int

private structure CallTest where
  selectorAddr : Int
  selector : Int
  guardAddr : Int
  guard : Int

private def scanOne (c : FlatState) : Instr → Option (FlatState × List CallTest)
  | .add d => some (⟨(c.head, d) :: c.writes, c.head⟩, [])
  | .move d => some (⟨c.writes, c.head + d⟩, [])
  | .dynCall n =>
    let target := c.head + (n : Int)
    some (c, [⟨c.head, c.writes.read c.head, target, c.writes.read target⟩])
  | _ => none

private def scan (c : FlatState) : Body → Option (FlatState × List CallTest)
  | [] => some (c, [])
  | i :: rest => do
    let (d, tests) ← scanOne c i
    let (e, later) ← scan d rest
    return (e, tests ++ later)

private def staysNonzero (value drift : Int) : Bool :=
  value != 0 && (drift == 0 || decide (0 < value ∧ 0 < drift) ||
    decide (value < 0 ∧ drift < 0) || value % drift != 0)

private theorem staysNonzero_sound {v d : Int} (h : staysNonzero v d = true) (k : Nat) :
    v + (k : Int) * d ≠ 0 := by
  simp only [staysNonzero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨hv, ((rfl | hp) | hn) | hm⟩
  · simpa
  · have hprod := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt hp.2)
    omega
  · have hprod := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (Int.le_of_lt hn.2)
    omega
  · intro he
    have hv' : v = -((k : Int) * d) := by omega
    have hd : d ∣ v := by rw [hv', Int.dvd_neg]; exact Int.dvd_mul_left k d
    exact hm (Int.emod_eq_zero_of_dvd hd)

private def staysSkipped (drift : Tape) (test : CallTest) : Bool :=
  (test.guard == 0 && drift test.guardAddr == 0) ||
    staysNonzero test.selector (drift test.selectorAddr)

private theorem staysSkipped_sound {drift : Tape} {test : CallTest}
    (h : staysSkipped drift test = true) (k : Nat) :
    test.guard + (k : Int) * drift test.guardAddr = 0 ∨
      test.selector + (k : Int) * drift test.selectorAddr ≠ 0 := by
  simp only [staysSkipped, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hg, hd⟩ | h
  · left; simp [hg, hd]
  · exact Or.inr (staysNonzero_sound h k)

private def affineTape (writes : TapeLog) (drift : Tape) (k : Nat) : Tape :=
  fun a => writes.read a + (k : Int) * drift a

private theorem affineTape_add (writes : TapeLog) (drift : Tape) (k : Nat) (a d : Int) :
    (affineTape writes drift k).add a d = affineTape ((a, d) :: writes) drift k := by
  funext b
  by_cases h : b = a <;> simp [affineTape, TapeLog.read, Tape.add, h] <;> omega

private theorem skipDynamic {body rest : Body} {t : Tape} {h : Int} {n : Nat}
    (hskip : t (h + (n : Int)) = 0 ∨ t h ≠ 0) :
    Steps [body] ⟨t, h, .dynCall n :: rest⟩ ⟨t, h, rest⟩ := by
  have hcall : Steps [body] ⟨t, h, .dynCall n :: rest⟩
      ⟨t, h + (n : Int), .schedMove n :: rest⟩ := by
    rcases hskip with hzero | hselector
    · exact Steps.dynCall_skip_zero _ _ _ _ hzero
    · apply Steps.single
      by_cases hg : t (h + (n : Int)) = 0
      · simp [step, hg]
      · by_cases hk : 0 ≤ t h
        · have hi : 1 ≤ (t h).toNat := by omega
          have hp : getProc? [body] (t h).toNat = none := List.getElem?_eq_none hi
          simp [step, hg, hk, hp]
        · simp [step, hg, hk]
  have he : h + (n : Int) - (n : Int) = h := by omega
  simpa only [he] using hcall.trans (Steps.schedMove_step t (h + (n : Int)) n rest)

private theorem scanOne_sound {c d : FlatState} {i : Instr} {tests : List CallTest}
    (h : scanOne c i = some (d, tests)) (drift : Tape) (k : Nat)
    (hskip : ∀ test ∈ tests, staysSkipped drift test = true) (body rest : Body) :
    Steps [body] ⟨affineTape c.writes drift k, c.head, i :: rest⟩
      ⟨affineTape d.writes drift k, d.head, rest⟩ := by
  cases i with
  | add v =>
    cases h
    rw [← affineTape_add]
    exact Steps.add_step _ _ _ _
  | move v => cases h; exact Steps.move_step _ _ _ _
  | dynCall n =>
    cases h
    exact skipDynamic (staysSkipped_sound (hskip _ List.mem_cons_self) k)
  | staticCall _ | schedMove _ => simp [scanOne] at h

private theorem scan_sound {c d : FlatState} {lead : Body} {tests : List CallTest}
    (h : scan c lead = some (d, tests)) (drift : Tape) (k : Nat)
    (hskip : ∀ test ∈ tests, staysSkipped drift test = true) (body rest : Body) :
    Steps [body] ⟨affineTape c.writes drift k, c.head, lead ++ rest⟩
      ⟨affineTape d.writes drift k, d.head, rest⟩ := by
  induction lead generalizing c tests with
  | nil => cases h; exact Steps.refl _ _
  | cons i lead ih =>
    cases hs : scanOne c i with
    | none => simp [scan, hs] at h
    | some r =>
      obtain ⟨e, earlier⟩ := r
      cases hl : scan e lead with
      | none => simp [scan, hs, hl] at h
      | some r =>
        obtain ⟨f, later⟩ := r
        simp [scan, hs, hl] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (scanOne_sound hs drift k (fun o ho => hskip o (List.mem_append_left _ ho)) body _).trans
          (ih hl (fun o ho => hskip o (List.mem_append_right _ ho)))

private def blank : FlatState := ⟨[], 0⟩

/-- Detect stationary self-reentry after a straight-line prefix followed by an active
    dynamic call. Only one pass over the prefix is needed to collect the earlier guards. -/
def checkStationaryPrefix (prefixBody : Body) : Bool :=
  match prefixBody.reverse with
  | .dynCall n :: rev =>
    match scan blank rev.reverse with
    | none => false
    | some (c, tests) =>
      c.head + (n : Int) == 0 && c.writes.read c.head == 0 && c.writes.read 0 != 0 &&
        tests.all (staysSkipped c.writes.read)
  | _ => false

private theorem stationaryPrefix_cycle {lead : Body} {n : Nat} {c : FlatState} {tests : List CallTest}
    (hscan : scan blank lead = some (c, tests)) (hhead : c.head + (n : Int) = 0)
    (hselector : c.writes.read c.head = 0) (hguard : c.writes.read 0 ≠ 0)
    (hskip : ∀ test ∈ tests, staysSkipped c.writes.read test = true) (suffix : Body) :
    NoHalt [lead ++ .dynCall n :: suffix] ⟨Tape.zero, 0, lead ++ .dynCall n :: suffix⟩ := by
  let body := lead ++ .dynCall n :: suffix
  let tape (k : Nat) : Tape := fun a => (k : Int) * c.writes.read a
  let I (r : Config) : Prop := ∃ (k : Nat) (tail : Body), r = ⟨tape k, 0, body ++ tail⟩
  apply noHalt_of_invariant I
  · intro r hr
    obtain ⟨k, tail, rfl⟩ := hr
    have ht0 : affineTape blank.writes c.writes.read k = tape k := by
      funext a
      simp [affineTape, blank, TapeLog.read, tape]
    have ht1 : affineTape c.writes c.writes.read k = tape (k + 1) := by
      funext a
      simp only [affineTape, tape, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
    have hs := scan_sound hscan c.writes.read k hskip body (.dynCall n :: suffix ++ tail)
    rw [ht0, ht1] at hs
    have hcast : ((k + 1 : Nat) : Int) ≠ 0 := by omega
    have hsel : tape (k + 1) c.head = 0 := by simp [tape, hselector]
    have hgd : tape (k + 1) 0 ≠ 0 := Int.mul_ne_zero hcast hguard
    have hstep : step [body] ⟨tape (k + 1), c.head, .dynCall n :: suffix ++ tail⟩ =
        some ⟨tape (k + 1), 0, body ++ .schedMove n :: suffix ++ tail⟩ := by
      simp [step, hsel, hgd, hhead, getProc?]
    obtain ⟨a, ha⟩ := hs
    refine ⟨a, ⟨tape (k + 1), 0, body ++ .schedMove n :: suffix ++ tail⟩, ?_, ?_⟩
    · simpa [body, blank, List.append_assoc] using ha.trans (StepN.single hstep)
    · exact ⟨k + 1, .schedMove n :: suffix ++ tail, by simp [List.append_assoc]⟩
  · refine ⟨0, [], ?_⟩
    simp [tape, body]
    rfl


theorem checkStationaryPrefix_sound {prefixBody : Body}
    (h : checkStationaryPrefix prefixBody = true) (suffix : Body) :
    NoHalt [prefixBody ++ suffix] ⟨Tape.zero, 0, prefixBody ++ suffix⟩ := by
  unfold checkStationaryPrefix at h
  split at h
  · rename_i n rev hrev
    split at h
    · simp at h
    · rename_i c tests hscan
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      have he : prefixBody = rev.reverse ++ [.dynCall n] := by
        simpa [List.reverse_cons] using congrArg List.reverse hrev
      rw [he, List.append_assoc, List.singleton_append]
      exact @stationaryPrefix_cycle rev.reverse n c tests hscan h.1.1.1 h.1.1.2 h.1.2
        (List.all_eq_true.mp h.2) suffix
  · simp at h

end Promo.SmallUpper
