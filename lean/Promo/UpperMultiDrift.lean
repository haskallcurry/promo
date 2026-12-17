import Promo.UpperMultiCertificate

namespace Promo.UpperMulti

open SmallUpper

/-- On a nonzero current cell, a dynamic call in a two-procedure program either invokes
the second procedure or returns to the current head without changes. -/
private theorem dyn_nonzero {main body rest : Body} {t : Tape} {h : Int} {d : Nat}
    (hnz : t h ≠ 0) :
    (t (h + d) ≠ 0 ∧
      StepN [main, body] 1 ⟨t, h, .dynCall d :: rest⟩
        ⟨t, h + d, body ++ .schedMove d :: rest⟩) ∨
    StepN [main, body] 2 ⟨t, h, .dynCall d :: rest⟩ ⟨t, h, rest⟩ := by
  by_cases hg : t (h + d) = 0
  · right
    refine .tail (c2 := ⟨t, h + d, .schedMove d :: rest⟩) (by simp [step, hg]) ?_
    have heq : h + (d : Int) - d = h := by omega
    exact .single (by simp [step, heq])
  · by_cases hk : t h = 1
    · exact Or.inl ⟨hg, .single (by simp [step, hg, hk, getProc?])⟩
    · right
      have hskip : step [main, body] ⟨t, h, .dynCall d :: rest⟩ =
          some ⟨t, h + d, .schedMove d :: rest⟩ := by
        by_cases hpos : 0 ≤ t h
        · have habsent : getProc? [main, body] (t h).toNat = none := by
            simp [getProc?]
            omega
          simp [step, hg, hpos, habsent]
        · simp [step, hg, hpos]
      have heq : h + (d : Int) - d = h := by omega
      exact .tail hskip (.single (by simp [step, heq]))

private def drifting (first : Nat) (other : Option Nat) (suffix : Body) : Body :=
  [.dynCall first, .add (-1), .move (-1), .add 1] ++
    (other.toList.map Instr.dynCall) ++ .staticCall 1 :: suffix

/-- This recursive procedure always makes another call before its continuation. The
rightmost cell which may be nonzero bounds all dynamic call destinations, and all
cells to its left remain nonnegative. -/
theorem noHalt_drifting {main suffix : Body} {first : Nat} {other : Option Nat}
    {t : Tape} {h cap : Int} {stack : Body}
    (hh : h ≤ cap) (hnz : t h ≠ 0) (hle : ∀ a < cap, 0 ≤ t a) (hgt : ∀ a > cap, t a = 0) :
    NoHalt [main, drifting first other suffix] ⟨t, h, drifting first other suffix ++ stack⟩ := by
  let body := drifting first other suffix
  let I : Config → Prop := fun c =>
    ∃ t h stack, c = ⟨t, h, body ++ stack⟩ ∧
      h ≤ cap ∧ t h ≠ 0 ∧ (∀ a < cap, 0 ≤ t a) ∧ (∀ a > cap, t a = 0)
  refine @noHalt_of_invariant [main, body] I ?_ _ ⟨t, h, stack, rfl, hh, hnz, hle, hgt⟩
  intro c hc
  obtain ⟨t, h, stack, rfl, hh, hnz, hle, hgt⟩ := hc
  let next := (other.toList.map Instr.dynCall) ++ .staticCall 1 :: (suffix ++ stack)
  have heq : body ++ stack = .dynCall first :: .add (-1) :: .move (-1) :: .add 1 :: next := by
    simp [body, drifting, next, List.append_assoc]
  rw [heq]
  rcases dyn_nonzero (main := main) (body := body) (d := first) (rest :=
    .add (-1) :: .move (-1) :: .add 1 :: next) hnz with ⟨hg, hs⟩ | hs
  · have hh' : h + (first : Int) ≤ cap := by
      apply Classical.byContradiction
      intro hk
      exact hg (hgt _ (by omega))
    exact ⟨0, _, hs, ⟨t, _, _, rfl, hh', hg, hle, hgt⟩⟩
  · let mid := h + (-1 : Int)
    let t' := (t.add h (-1)).add mid 1
    have hm : mid < cap := by dsimp [mid]; omega
    have hn' : 0 < t' mid := by
      have hz := hle mid hm
      have he : mid ≠ h := by dsimp [mid]; omega
      simp [t', Tape.add_other _ he]
      omega
    have hle' : ∀ a < cap, 0 ≤ t' a := by
      intro a ha
      have hz := hle a ha
      have hz' : a = h → 0 < t a := by intro e; subst a; omega
      by_cases e : a = mid
      · subst a; omega
      · by_cases e' : a = h
        · subst a
          simp [t', Tape.add_other _ e]
          omega
        · simp [t', Tape.add_other _ e, Tape.add_other _ e', hz]
    have hgt' : ∀ a > cap, t' a = 0 := by
      intro a ha
      have e : a ≠ mid := by omega
      have e' : a ≠ h := by omega
      simp [t', Tape.add_other _ e, Tape.add_other _ e', hgt _ ha]
    have hadd : StepN [main, body] 3 ⟨t, h, .add (-1) :: .move (-1) :: .add 1 :: next⟩
        ⟨t', mid, next⟩ := .tail rfl (.tail rfl (.single rfl))
    have henter : StepN [main, body] 1 ⟨t', mid, .staticCall 1 :: (suffix ++ stack)⟩
        ⟨t', mid, body ++ (suffix ++ stack)⟩ := by
      have hnz' : t' mid ≠ 0 := by omega
      exact .single (by simp [step, hnz', getProc?])
    have hd : I ⟨t', mid, body ++ (suffix ++ stack)⟩ :=
      ⟨t', mid, _, rfl, by omega, by omega, hle', hgt'⟩
    cases other with
    | none => exact ⟨5, _, hs.trans (hadd.trans henter), hd⟩
    | some second =>
      have hadd' : StepN [main, body] 3 ⟨t, h, .add (-1) :: .move (-1) :: .add 1 :: next⟩
        ⟨t', mid, .dynCall second :: .staticCall 1 :: suffix ++ stack⟩ := by
        simpa [next] using hadd
      rcases dyn_nonzero (main := main) (body := body) (d := second)
        (rest := .staticCall 1 :: suffix ++ stack) (t := t') (h := mid) (by omega) with
        ⟨hg, hs'⟩ | hs'
      · have hm' : mid + (second : Int) ≤ cap := by
          apply Classical.byContradiction
          intro hk
          exact hg (hgt' _ (by omega))
        exact ⟨5, _, hs.trans (hadd'.trans hs'), ⟨t', _, _, rfl, hm', hg, hle', hgt'⟩⟩
      · exact ⟨7, _, hs.trans (hadd'.trans (hs'.trans henter)), hd⟩


private def driftingShape : Body → Option (Nat × Option Nat × Body)
  | .dynCall first :: .add (-1) :: .move (-1) :: .add 1 :: .staticCall 1 :: suffix =>
    some (first, none, suffix)
  | .dynCall first :: .add (-1) :: .move (-1) :: .add 1 ::
      .dynCall second :: .staticCall 1 :: suffix =>
    some (first, some second, suffix)
  | _ => none

private theorem driftingShape_sound {b suffix : Body} {first : Nat} {other : Option Nat}
    (h : driftingShape b = some (first, other, suffix)) : b = drifting first other suffix := by
  fun_cases driftingShape b <;> simp_all [driftingShape, drifting]
  obtain ⟨_, rfl, _⟩ := h
  rfl

private def capOK (c : SmallUpper.State) : Bool :=
  c.writes.all fun (a, _) =>
    if a < c.head then decide (0 ≤ c.writes.read a)
    else if c.head < a then c.writes.read a == 0
    else true

private theorem read_zero_of_absent {w : SmallUpper.TapeLog} {a : Int}
    (h : a ∉ w.map Prod.fst) : w.read a = 0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b, v⟩ := p
    have ⟨hab, hw⟩ : a ≠ b ∧ a ∉ List.map Prod.fst w := by simpa using h
    simpa [SmallUpper.TapeLog.read, hab] using ih hw

private theorem capOK_sound {c : SmallUpper.State} (h : capOK c = true) :
    (∀ a < c.head, 0 ≤ c.writes.read a) ∧ (∀ a > c.head, c.writes.read a = 0) := by
  have hc := List.all_eq_true.mp h
  have hchecks {a : Int} (ha : a ∈ c.writes.map Prod.fst) :
      if a < c.head then 0 ≤ c.writes.read a
      else if c.head < a then c.writes.read a = 0 else True := by
    obtain ⟨⟨b, v⟩, hm, rfl⟩ := List.mem_map.mp ha
    specialize hc (b, v) hm
    by_cases hlt : b < c.head
    · simpa [hlt] using hc
    · by_cases hgt : c.head < b
      · simpa [hlt, hgt] using hc
      · simp [hlt, hgt]
  constructor
  · intro a ha
    by_cases hm : a ∈ c.writes.map Prod.fst
    · simpa [ha] using hchecks hm
    · simp [read_zero_of_absent hm]
  · intro a ha
    by_cases hm : a ∈ c.writes.map Prod.fst
    · have hnot : ¬ a < c.head := by omega
      simpa [ha, hnot] using hchecks hm
    · simp [read_zero_of_absent hm]

private def driftHere (body : Body) (c : SmallUpper.State) : Bool :=
  decide (c.pending.take body.length = body) && (c.writes.read c.head != 0) && capOK c

private theorem driftHere_sound {main suffix : Body} {first : Nat} {other : Option Nat}
    {c : SmallUpper.State} (h : driftHere (drifting first other suffix) c = true) :
    NoHalt [main, drifting first other suffix] c.config := by
  simp only [driftHere, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨hpre, hnz⟩, hcap⟩ := h
  have hsplit : c.pending = drifting first other suffix ++ c.pending.drop
      (drifting first other suffix).length := by
    simpa only [hpre] using (List.take_append_drop (drifting first other suffix).length c.pending).symm
  obtain ⟨hl, hg⟩ := capOK_sound hcap
  unfold SmallUpper.State.config
  rw [hsplit]
  exact @noHalt_drifting main suffix first other _ _ c.head _ (by omega) hnz hl hg

private def driftSearch (main body : Body) : Nat → SmallUpper.State → Bool
  | 0, c => driftHere body c
  | fuel + 1, c =>
    driftHere body c ||
      match SmallUpper.stepState [main, body] c with
      | none => false
      | some c' => driftSearch main body fuel c'

private theorem driftSearch_sound {main suffix : Body} {first : Nat} {other : Option Nat}
    {fuel : Nat} {c : SmallUpper.State}
    (h : driftSearch main (drifting first other suffix) fuel c = true) :
    NoHalt [main, drifting first other suffix] c.config := by
  induction fuel generalizing c with
  | zero => exact @driftHere_sound main suffix first other c h
  | succ k ih =>
    simp only [driftSearch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact @driftHere_sound main suffix first other c h
    · split at h
      · simp at h
      · rename_i c' hs
        have hstep := SmallUpper.stepState_spec hs
        intro n d hr hhalt
        cases hr with
        | refl => simp [StepN.halting_step_none hhalt] at hstep
        | tail he hr =>
          rw [hstep] at he
          cases he
          exact (ih h hr) hhalt

/-- Check whether a guarded invocation reaches the drifting recursive procedure. -/
def checkDrift (fuel : Nat) : List Body → Bool
  | [main, body] => (driftingShape body).isSome && driftSearch main body fuel ⟨[], 0, main⟩
  | _ => false

theorem checkDrift_sound {procs : List Body} {fuel : Nat} {out : Int}
    (h : checkDrift fuel procs = true) (hh : ZeroHaltsWith procs out) : False := by
  fun_cases checkDrift fuel procs
  · rename_i main body
    simp only [checkDrift, Bool.and_eq_true] at h
    cases hs : driftingShape body with
    | none => simp [hs] at h
    | some shape =>
      obtain ⟨first, other, suffix⟩ := shape
      obtain rfl := driftingShape_sound hs
      obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
      exact driftSearch_sound h.2 hn hp
  · simp [checkDrift] at h

end Promo.UpperMulti
