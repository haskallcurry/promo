import Promo.SmallUpper
import Promo.UpperMultiQuiet

namespace Promo.UpperFrontier

open SmallUpper (NoHalt)

/-- Head displacement when calls return at their targets. A dynamic instruction's
    scheduled move is included in its net displacement of zero. -/
def displacement : Body → Int
  | [] => 0
  | .move d :: rest => d + displacement rest
  | .schedMove k :: rest => -(k : Int) + displacement rest
  | _ :: rest => displacement rest

/-- Every write and call target is at or to the right of the nominal final head.
    At a dynamic call we compare the target offset with the remaining displacement. -/
def touchesAboveEnd : Body → Bool
  | [] => true
  | .add _ :: rest | .staticCall _ :: rest =>
      decide (displacement rest ≤ 0) && touchesAboveEnd rest
  | .dynCall k :: rest => decide (displacement rest ≤ (k : Int)) && touchesAboveEnd rest
  | _ :: rest => touchesAboveEnd rest

private theorem static_step (body rest : Body) (t : Tape) (h : Int) (k : Nat) :
    step [body] ⟨t, h, .staticCall k :: rest⟩ =
      some ⟨t, h, (if t h ≠ 0 ∧ k = 0 then body else []) ++ rest⟩ := by
  cases k <;> by_cases hz : t h = 0 <;> simp [step, getProc?, hz]

private theorem dynamic_step (body rest : Body) (t : Tape) (h : Int) (k : Nat) :
    step [body] ⟨t, h, .dynCall k :: rest⟩ =
      some ⟨t, h + k, (if t (h + k) ≠ 0 ∧ t h = 0 then body else []) ++ .schedMove k :: rest⟩ := by
  by_cases hg : t (h + k) = 0
  · simp [step, hg]
  · by_cases hs : t h = 0
    · simp [step, hg, hs, getProc?]
    · by_cases hp : 0 ≤ t h
      · have absent : getProc? [body] (t h).toNat = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [step, hg, hs, hp, absent]
      · simp [step, hg, hs, hp]

/-- When the only procedure has nonpositive nominal displacement and its writes
    and call targets are at or above its nominal final head, every completed call
    can only shift the remaining instructions left. A list satisfying the same
    location check finishes at or left of its nominal end, and preserves every
    cell strictly left of its actual end. -/
theorem return_effect {body : Body} (hshift : displacement body ≤ 0)
    (hbody : touchesAboveEnd body = true) {n : Nat} {t : Tape} {h : Int} {b : Body}
    {c : Config} (run : StepN [body] n ⟨t, h, b⟩ c) (halt : c.pending = [])
    (safe : touchesAboveEnd b = true) :
    c.head ≤ h + displacement b ∧ ∀ a < c.head, c.tape a = t a := by
  induction n using Nat.strongRecOn generalizing t h b c with
  | ind n ih =>
    have after_call {k : Nat} {target : Int} {rest : Body} {called : Prop} [Decidable called]
        (hk : k < n) (hr : StepN [body] k ⟨t, target, (if called then body else []) ++ rest⟩ c)
        (hrest : touchesAboveEnd rest = true) (hle : displacement rest ≤ 0) :
        c.head ≤ target + displacement rest ∧ ∀ a < c.head, c.tape a = t a := by
      obtain ⟨m, l, u, j, hlen, subrun, tailrun⟩ := UpperMulti.split_halt hr halt
      have ⟨hj, hu⟩ : j ≤ target ∧ ∀ a < j, u a = t a := by
        by_cases call : called
        · rw [ite_eq_left call] at subrun
          obtain ⟨hj, hu⟩ := ih m (by omega) subrun rfl hbody
          change j ≤ target + displacement body at hj
          exact ⟨by omega, hu⟩
        · rw [ite_eq_right call] at subrun
          cases subrun with
          | refl => exact ⟨Int.le_refl _, fun _ _ => rfl⟩
          | tail hs _ => simp [step] at hs
      obtain ⟨hc, ht⟩ := ih l (by omega) tailrun halt hrest
      exact ⟨by omega, fun a ha => (ht a ha).trans (hu a (by omega))⟩
    cases n with
    | zero =>
      cases run
      change b = [] at halt
      subst b
      simp [displacement]
    | succ n =>
      cases b with
      | nil =>
        cases run with
        | tail hs _ => simp [step] at hs
      | cons i rest =>
        cases run with
        | tail hs hr =>
          cases i with
          | add d =>
            have ⟨hdis, hsafe⟩ : displacement rest ≤ 0 ∧ touchesAboveEnd rest = true := by
              simpa [touchesAboveEnd] using safe
            simp only [step, Option.some.injEq] at hs
            cases hs
            obtain ⟨hc, ht⟩ := ih n (by omega) hr halt hsafe
            exact ⟨hc, fun a ha => (ht a ha).trans (Tape.add_other _ (by omega) d)⟩
          | move d =>
            simp only [step, Option.some.injEq] at hs
            cases hs
            simpa only [displacement, Int.add_assoc] using ih n (by omega) hr halt safe
          | schedMove k =>
            simp only [step, Option.some.injEq] at hs
            cases hs
            simpa only [displacement, Int.sub_eq_add_neg, Int.add_assoc] using
              ih n (by omega) hr halt safe
          | staticCall k =>
            have ⟨hdis, hsafe⟩ : displacement rest ≤ 0 ∧ touchesAboveEnd rest = true := by
              simpa [touchesAboveEnd] using safe
            rw [static_step] at hs
            cases hs
            exact after_call (rest := rest) (by omega) hr hsafe hdis
          | dynCall k =>
            have ⟨hdis, hsafe⟩ : displacement rest ≤ (k : Int) ∧ touchesAboveEnd rest = true := by
              simpa [touchesAboveEnd] using safe
            rw [dynamic_step] at hs
            cases hs
            have hret : displacement (.schedMove k :: rest) ≤ 0 := by
              simp only [displacement]
              omega
            obtain ⟨hc, ht⟩ := after_call (by omega) hr hsafe hret
            simp only [displacement] at hc ⊢
            exact ⟨by omega, ht⟩

private def pulse (d : Int) : Body := [.move (-1), .add d, .move (-1)]

private def BlankLeft (t : Tape) (h : Int) : Prop := ∀ a < h, t a = 0

/-- A prefix with nonpositive displacement retains the blank half-line below its final head. The
    following `<+<@` or `<-<@` writes a nonzero guard in that half-line and
    recurses from it using the next blank cell as selector zero. -/
private theorem no_halt {body pre rest : Body} {d : Int}
    (shape : body = pre ++ (pulse d ++ .dynCall 1 :: rest)) (hd : d ≠ 0)
    (shift : displacement body ≤ 0) (safe : touchesAboveEnd body = true)
    (shiftPre : displacement pre ≤ 0) (safePre : touchesAboveEnd pre = true)
    {t : Tape} {h : Int} (blank : BlankLeft t h) : NoHalt [body] ⟨t, h, body⟩ := by
  intro n c run halt
  induction n using Nat.strongRecOn generalizing t h c with
  | ind n ih =>
    have entry : StepN [body] n ⟨t, h, pre ++ (pulse d ++ .dynCall 1 :: rest)⟩ c := by
      simpa only [← shape] using run
    obtain ⟨k, m, u, j, hlen, hp, htail⟩ := UpperMulti.split_halt entry halt
    obtain ⟨hhead, htape⟩ := return_effect shift safe hp rfl safePre
    change j ≤ h + displacement pre at hhead
    have hblank : BlankLeft u j := fun a ha => (htape a ha).trans (blank a (by omega))
    obtain ⟨l, r, v, head, hlen', hw, hc⟩ := UpperMulti.split_halt htail halt
    let dest := j + (-1 : Int)
    let sel := dest + (-1 : Int)
    have writes : StepN [body] 3 ⟨u, j, pulse d⟩ ⟨u.add dest d, sel, []⟩ :=
      .tail rfl (.tail rfl (.single rfl))
    obtain ⟨rfl, hcfg⟩ := StepN.halted_unique_steps hw rfl writes rfl
    injection hcfg with hv he
    subst v head
    cases hc with
    | refl => simp at halt
    | tail hs hr =>
      have hmove : sel + (1 : Nat) = dest := by dsimp [sel]; omega
      have hsel : u.add dest d sel = 0 := by
        have hne : sel ≠ dest := by dsimp [sel]; omega
        have hj : sel < j := by dsimp [sel, dest]; omega
        rw [Tape.add_other _ hne, hblank _ hj]
      have hguard : u.add dest d dest ≠ 0 := by
        have hj : dest < j := by dsimp [dest]; omega
        simpa [hblank _ hj] using hd
      have hstep : step [body] ⟨u.add dest d, sel, .dynCall 1 :: rest⟩ =
          some ⟨u.add dest d, dest, body ++ .schedMove 1 :: rest⟩ := by
        rw [dynamic_step, hmove, ite_eq_left ⟨hguard, hsel⟩]
      rw [hstep] at hs
      cases hs
      obtain ⟨q, s, w, endHead, hsizes, inner, _⟩ := UpperMulti.split_halt hr halt
      have hleft : BlankLeft (u.add dest d) dest := by
        intro a ha
        rw [Tape.add_other _ (by omega), hblank _ (by dsimp [dest] at ha; omega)]
      exact ih q (by omega) hleft inner rfl

private def frontierSuffix : Body → Option (Int × Body)
  | .move (-1) :: .add d :: .move (-1) :: .dynCall 1 :: rest => some (d, rest)
  | _ => none

private theorem frontierSuffix_sound {b rest : Body} {d : Int}
    (h : frontierSuffix b = some (d, rest)) : b = pulse d ++ .dynCall 1 :: rest := by
  fun_cases frontierSuffix b <;> simp_all [frontierSuffix, pulse]

private def checkedSplit (b : Body) (k : Nat) : Bool :=
  match frontierSuffix (b.drop k) with
  | none => false
  | some (d, _) => (d != 0) && decide (displacement (b.take k) ≤ 0) && touchesAboveEnd (b.take k)

/-- Check that a singleton program descends into a fresh cell on every invocation
    that finishes its prefix. -/
def checkFrontier (b : Body) : Bool :=
  decide (displacement b ≤ 0) && touchesAboveEnd b && (List.range b.length).any (checkedSplit b)

theorem checkFrontier_sound {b : Body} (h : checkFrontier b = true) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  have ⟨⟨hshift, hsafe⟩, hsome⟩ :
      (displacement b ≤ 0 ∧ touchesAboveEnd b = true) ∧
        (List.range b.length).any (checkedSplit b) = true := by
    simpa [checkFrontier] using h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hsome
  cases hs : frontierSuffix (b.drop k) with
  | none => simp [checkedSplit, hs] at hk
  | some dr =>
    obtain ⟨d, rest⟩ := dr
    have ⟨⟨hd, hpreShift⟩, hpre⟩ :
        (d ≠ 0 ∧ displacement (b.take k) ≤ 0) ∧ touchesAboveEnd (b.take k) = true := by
      simpa [checkedSplit, hs] using hk
    have hshape : b = b.take k ++ (pulse d ++ .dynCall 1 :: rest) := by
      rw [← frontierSuffix_sound hs, List.take_append_drop]
    exact @no_halt b (b.take k) rest d hshape hd hshift hsafe hpreShift hpre Tape.zero 0 (fun _ _ => rfl)

end Promo.UpperFrontier
