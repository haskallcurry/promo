import Promo.UpperSixCore

namespace Promo.UpperMulti

open SmallUpper

/-- Two recursive calls with a sweep in between. The second call can also be
dynamic when the sweep goes left and writes a selector of one. -/
def sweepBody (dir delta : Int) (early dynamic : Bool) : Body :=
  (if early then [.add delta] else []) ++
    [.move dir, .staticCall 1, .add (-delta)] ++
    (if dynamic then [.dynCall 1, .move 1]
     else [.move (-dir)] ++ (if early then [] else [.add delta]) ++ [.staticCall 1])

private structure Sweep where
  dir : Int
  delta : Int
  early : Bool
  dynamic : Bool
  dir_ne : dir ≠ 0
  delta_ne : delta ≠ 0
  dynamic_params : dynamic = true → dir = -1 ∧ delta = -1 ∧ early = true

private def Sweep.body (s : Sweep) : Body :=
  sweepBody s.dir s.delta s.early s.dynamic

private def Sweep.main (s : Sweep) : Body := sixMain s.delta

private def Sweep.procs (s : Sweep) : List Body := [s.main, s.body]

private def Sweep.close (s : Sweep) : Body :=
  if s.dynamic then [.dynCall 1, .move 1]
  else [.move (-s.dir)] ++ (if s.early then [] else [.add s.delta]) ++ [.staticCall 1]

private def Sweep.returnTo (s : Sweep) (rest : Body) : Body :=
  if s.dynamic then [.schedMove 1, .move 1] ++ rest else rest

private def Sweep.before (s : Sweep) (t : Tape) (h : Int) : Tape :=
  if s.early then t.add h s.delta else t

private def Sweep.finish (s : Sweep) (t : Tape) (h : Int) : Tape :=
  if s.early then t else t.add h s.delta

private def offset (h dir : Int) (n : Nat) : Int := h + (n : Int) * dir

private theorem offset_succ (h dir : Int) (n : Nat) :
    offset h dir (n + 1) = offset (h + dir) dir n := by
  simp only [offset, Int.natCast_succ, Int.add_mul, Int.one_mul]
  omega

private theorem offset_ahead_ne (s : Sweep) (h : Int) (n : Nat) :
    offset (h + s.dir) s.dir n ≠ h := by
  rw [← offset_succ]
  intro he
  have hm : ((n + 1 : Nat) : Int) * s.dir = 0 := by
    unfold offset at he
    omega
  have hn : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  exact (Int.mul_eq_zero.mp hm).elim hn s.dir_ne

private theorem offset_inj (s : Sweep) {h : Int} {i j : Nat}
    (he : offset h s.dir i = offset h s.dir j) : i = j := by
  have hm : ((i : Int) - (j : Int)) * s.dir = 0 := by
    rw [Int.sub_mul]
    unfold offset at he
    omega
  rcases Int.mul_eq_zero.mp hm with hm | hm
  · omega
  · exact (s.dir_ne hm).elim

/-- A run of cells of value `-delta`, followed by an empty half-line. -/
private def stripe (s : Sweep) (t : Tape) (h : Int) (n : Nat) : Prop :=
  (∀ i : Nat, i < n → t (offset h s.dir i) = -s.delta) ∧
    (∀ i : Nat, n ≤ i → t (offset h s.dir i) = 0)

private theorem stripe_next {s : Sweep} {t : Tape} {h : Int} {n : Nat}
    (hs : stripe s t h (n + 1)) : stripe s t (h + s.dir) n := by
  constructor
  · intro i hi
    rw [← offset_succ]
    exact hs.1 (i + 1) (by omega)
  · intro i hi
    rw [← offset_succ]
    exact hs.2 (i + 1) (by omega)

private theorem stripe_before (s : Sweep) {t : Tape} {h : Int} {n : Nat}
    (hs : stripe s t (h + s.dir) n) :
    stripe s (s.before t h) (h + s.dir) n := by
  have he (i : Nat) : s.before t h (offset (h + s.dir) s.dir i) =
      t (offset (h + s.dir) s.dir i) := by
    cases hs : s.early
    · simp [Sweep.before, hs]
    · simp [Sweep.before, hs, Tape.add_other _ (offset_ahead_ne s h i)]
  exact ⟨fun i hi => (he i).trans (hs.1 i hi), fun i hi => (he i).trans (hs.2 i hi)⟩

private theorem prefix_steps (s : Sweep) (t : Tape) (h : Int) (rest : Body) :
    Steps s.procs ⟨t, h, s.body ++ rest⟩
      ⟨s.before t h, h + s.dir, .staticCall 1 :: .add (-s.delta) :: s.close ++ rest⟩ := by
  cases he : s.early
  · refine ⟨1, StepN.single ?_⟩
    simp [Sweep.body, sweepBody, Sweep.before, Sweep.close, he, step]
  · refine ⟨2, StepN.tail (c2 := ⟨t.add h s.delta, h,
      .move s.dir :: .staticCall 1 :: .add (-s.delta) :: s.close ++ rest⟩) ?_
      (StepN.single (by simp [step, Sweep.before, he]))⟩
    simp [Sweep.body, sweepBody, Sweep.close, he, step]

private theorem close_steps (s : Sweep) (t : Tape) (h : Int) (rest : Body)
    (ht : t (h + s.dir) = -s.delta) :
    ∃ k, StepN s.procs (k + 1) ⟨t, h + s.dir, s.close ++ rest⟩
      ⟨s.finish t h, h,
        if s.finish t h h = 0 then rest else s.body ++ s.returnTo rest⟩ := by
  cases hd : s.dynamic
  · have hm : h + s.dir + -s.dir = h := by omega
    have hl : step s.procs ⟨s.finish t h, h, .staticCall 1 :: rest⟩ =
        some ⟨s.finish t h, h,
          if s.finish t h h = 0 then rest else s.body ++ s.returnTo rest⟩ := by
      by_cases hz : s.finish t h h = 0 <;>
        simp [step, hz, Sweep.procs, Sweep.returnTo, hd, getProc?]
    cases he : s.early
    · refine ⟨2, StepN.tail (c2 := ⟨t, h, .add s.delta :: .staticCall 1 :: rest⟩) ?_
        (StepN.tail (c2 := ⟨s.finish t h, h, .staticCall 1 :: rest⟩) ?_ (.single hl))⟩
      · simp [Sweep.close, hd, he, step, hm]
      · simp [step, Sweep.finish, he]
    · refine ⟨1, StepN.tail (c2 := ⟨s.finish t h, h, .staticCall 1 :: rest⟩) ?_ (.single hl)⟩
      simp [Sweep.close, Sweep.finish, hd, he, step, hm]
  · obtain ⟨hdir, hdelta, he⟩ := s.dynamic_params hd
    have hfinish : s.finish t h = t := by simp [Sweep.finish, he]
    have hleft : h - (1 : Int) = h + s.dir := by omega
    have hright : h + s.dir + (1 : Int) = h := by omega
    have hk : t (h + s.dir) = 1 := by omega
    rw [hfinish]
    by_cases hz : t h = 0
    · refine ⟨2, StepN.tail (c2 := ⟨t, h, .schedMove 1 :: .move 1 :: rest⟩) ?_
        (StepN.tail (c2 := ⟨t, h + s.dir, .move 1 :: rest⟩) ?_ (.single ?_))⟩
      · simp [Sweep.close, hd, step, hright, hz]
      · simp [step, hleft]
      · simp [step, hright, hz]
    · refine ⟨0, .single ?_⟩
      simp [Sweep.close, Sweep.returnTo, hd, step, hright, hk, hz, Sweep.procs, getProc?]

private theorem phase_head (s : Sweep) (t : Tape) (h : Int) (n : Nat)
    (hs : stripe s t (h + s.dir) n) :
    ((s.before t h).set (offset (h + s.dir) s.dir n) (-s.delta)) (h + s.dir) = -s.delta := by
  by_cases hp : h + s.dir = offset (h + s.dir) s.dir n
  · exact ite_eq_left hp
  · have hn : 0 < n := by
      cases n with
      | zero => exact False.elim (hp (by simp [offset]))
      | succ _ => omega
    rw [Tape.set_other _ hp]
    simpa [offset] using (stripe_before s hs).1 0 hn

private theorem close_tape (s : Sweep) (t : Tape) (h : Int) (n : Nat) :
    s.finish ((s.before t h).set (offset (h + s.dir) s.dir n) (-s.delta)) h =
      (t.add h s.delta).set (offset (h + s.dir) s.dir n) (-s.delta) := by
  have hx := offset_ahead_ne s h n
  cases he : s.early
  · funext a
    by_cases ha : a = h
    · subst a
      simp [Sweep.before, Sweep.finish, he, Tape.set, Tape.add, Ne.symm hx]
    · simp [Sweep.before, Sweep.finish, he, Tape.set, Tape.add, ha]
  · simp [Sweep.before, Sweep.finish, he]

private theorem restore_ahead (s : Sweep) (t : Tape) (h : Int) (n : Nat)
    (ht : t (h + s.dir) = -s.delta) :
    (((t.add (h + s.dir) s.delta).set (offset (h + s.dir + s.dir) s.dir n)
      (-s.delta)).add (h + s.dir) (-s.delta)) =
        t.set (offset (h + s.dir) s.dir (n + 1)) (-s.delta) := by
  rw [offset_succ]
  have hx := offset_ahead_ne s (h + s.dir) n
  funext a
  by_cases ha : a = h + s.dir
  · subst a
    simp [Tape.set, Tape.add, Ne.symm hx, ht]
    omega
  · simp [Tape.set, Tape.add, ha]

/-- The first recursive call reaches the end of the stripe and unwinds. This
restores the stripe and fills its old boundary cell. -/
private theorem sweep_phase (s : Sweep) (n : Nat) (t : Tape) (h : Int) (rest : Body)
    (hs : stripe s t (h + s.dir) n) :
    Steps s.procs ⟨t, h, s.body ++ rest⟩
      ⟨(s.before t h).set (offset (h + s.dir) s.dir n) (-s.delta),
        h + s.dir, s.close ++ rest⟩ := by
  induction n generalizing t h rest with
  | zero =>
    have hz : s.before t h (h + s.dir) = 0 := by
      simpa [offset] using (stripe_before s hs).2 0 (by omega)
    have ht : (s.before t h).add (h + s.dir) (-s.delta) =
        (s.before t h).set (offset (h + s.dir) s.dir 0) (-s.delta) := by
      rw [Tape.add_eq_set]
      simp [offset, hz]
    exact (prefix_steps s t h rest).trans ⟨2, .tail
      (c2 := ⟨s.before t h, h + s.dir, .add (-s.delta) :: s.close ++ rest⟩)
      (by simp [step, hz]) (.single (by simp [step, ht]))⟩
  | succ n ih =>
    let t₀ := s.before t h
    let h₀ := h + s.dir
    let rest₀ := Instr.add (-s.delta) :: s.close ++ rest
    have hs₀ : stripe s t₀ h₀ (n + 1) := stripe_before s hs
    have ha : t₀ h₀ = -s.delta := by simpa [offset] using hs₀.1 0 (by omega)
    have hn : t₀ h₀ ≠ 0 := by simpa [ha] using s.delta_ne
    have hcall : Steps s.procs ⟨t₀, h₀, .staticCall 1 :: rest₀⟩ ⟨t₀, h₀, s.body ++ rest₀⟩ :=
      Steps.single (by simp [step, hn, Sweep.procs, getProc?])
    have hs₁ := stripe_next hs₀
    let t₁ := (s.before t₀ h₀).set (offset (h₀ + s.dir) s.dir n) (-s.delta)
    have hphase : Steps s.procs ⟨t₀, h₀, s.body ++ rest₀⟩
        ⟨t₁, h₀ + s.dir, s.close ++ rest₀⟩ := ih t₀ h₀ rest₀ hs₁
    obtain ⟨k, hk⟩ := close_steps s t₁ h₀ rest₀ (phase_head s t₀ h₀ n hs₁)
    have hf : s.finish t₁ h₀ =
        (t₀.add h₀ s.delta).set (offset (h₀ + s.dir) s.dir n) (-s.delta) :=
      close_tape s t₀ h₀ n
    have hz : s.finish t₁ h₀ h₀ = 0 := by
      rw [hf]
      simp [Tape.set, Ne.symm (offset_ahead_ne s h₀ n), ha]
      omega
    rw [ite_eq_left hz] at hk
    have hd : (s.finish t₁ h₀).add h₀ (-s.delta) =
        t₀.set (offset h₀ s.dir (n + 1)) (-s.delta) := by
      rw [hf]
      exact restore_ahead s t₀ h n ha
    have hlast : Steps s.procs ⟨s.finish t₁ h₀, h₀, rest₀⟩
        ⟨t₀.set (offset h₀ s.dir (n + 1)) (-s.delta), h₀, s.close ++ rest⟩ :=
      Steps.single (by simp [rest₀, step, hd])
    exact (prefix_steps s t h rest).trans (hcall.trans (hphase.trans (Steps.trans ⟨k + 1, hk⟩ hlast)))

private theorem sweep_entry_no_halt (s : Sweep) {t : Tape} {h : Int} {n : Nat} {rest : Body}
    (hv : 0 < (t h) * s.delta) (hs : stripe s t (h + s.dir) n) :
    NoHalt s.procs ⟨t, h, s.body ++ rest⟩ := by
  let I : Config → Prop := fun c =>
    ∃ t h n rest, c = ⟨t, h, s.body ++ rest⟩ ∧
      0 < (t h) * s.delta ∧ stripe s t (h + s.dir) n
  refine @noHalt_of_invariant s.procs I ?_ _ ⟨t, h, n, rest, rfl, hv, hs⟩
  intro c hc
  obtain ⟨t, h, n, rest, rfl, hv, hs⟩ := hc
  let tb := (s.before t h).set (offset (h + s.dir) s.dir n) (-s.delta)
  let tf := s.finish tb h
  obtain ⟨l, hl⟩ := sweep_phase s n t h rest hs
  obtain ⟨k, hk⟩ := close_steps s tb h rest (phase_head s t h n hs)
  have he : tf = (t.add h s.delta).set (offset (h + s.dir) s.dir n) (-s.delta) :=
    close_tape s t h n
  have hh : tf h = t h + s.delta := by
    rw [he]
    simp [Tape.set, Ne.symm (offset_ahead_ne s h n)]
  have hpos : 0 < tf h * s.delta := by
    rw [hh, Int.add_mul]
    have hsquare : 0 ≤ s.delta * s.delta := by
      by_cases hp : 0 ≤ s.delta
      · exact Int.mul_nonneg hp hp
      · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
    exact Int.add_pos_of_pos_of_nonneg hv hsquare
  have hnz : tf h ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hf i : tf (offset (h + s.dir) s.dir i) =
      if offset (h + s.dir) s.dir i = offset (h + s.dir) s.dir n then -s.delta
      else t (offset (h + s.dir) s.dir i) := by
    rw [he]
    simp [Tape.set, Tape.add_other _ (offset_ahead_ne s h i)]
  have hw : stripe s tf (h + s.dir) (n + 1) := by
    constructor
    · intro i hi
      rw [hf]
      split
      · rfl
      · rename_i hne
        have hni : i ≠ n := fun h => hne (by rw [h])
        exact hs.1 i (by omega)
    · intro i hi
      have hne : offset (h + s.dir) s.dir i ≠ offset (h + s.dir) s.dir n :=
        fun heq => (by omega : i ≠ n) (offset_inj s heq)
      rw [hf, ite_eq_right hne]
      exact hs.2 i (by omega)
  change StepN s.procs (k + 1) _ ⟨tf, h, if tf h = 0 then rest else s.body ++ s.returnTo rest⟩ at hk
  rw [ite_eq_right hnz] at hk
  refine ⟨l + k, _, ?_, ⟨tf, h, n + 1, s.returnTo rest, rfl, hpos, hw⟩⟩
  have hr := hl.trans hk
  simpa only [Nat.add_assoc] using hr

theorem sweep_noHalt (dir delta : Int) (early dynamic : Bool)
    (hdir : dir ≠ 0) (hdelta : delta ≠ 0)
    (hdyn : dynamic = true → dir = -1 ∧ delta = -1 ∧ early = true) :
    NoHalt [sixMain delta, sweepBody dir delta early dynamic]
      ⟨Tape.zero, 0, sixMain delta⟩ := by
  let s : Sweep := ⟨dir, delta, early, dynamic, hdir, hdelta, hdyn⟩
  let t := Tape.zero.add 0 delta
  have ht : t 0 = delta := by simp [t, Tape.zero]
  have hv : 0 < t 0 * s.delta := by
    rw [ht]
    change 0 < delta * delta
    by_cases hp : 0 < delta
    · exact Int.mul_pos hp hp
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  have hs : stripe s t (0 + s.dir) 0 := by
    refine ⟨fun _ hi => (by omega : False).elim, fun i _ => ?_⟩
    exact Tape.add_other Tape.zero (offset_ahead_ne s 0 i) delta
  apply noHalt_of_six_entry hdelta
  intro n c hr hc
  change StepN s.procs n ⟨t, 0, s.body⟩ c at hr
  exact sweep_entry_no_halt s (rest := []) hv hs (by simpa only [List.append_nil] using hr) hc

end Promo.UpperMulti
