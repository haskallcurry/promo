import Promo.Shortcuts
import Promo.SmallUpper

namespace Promo.UpperTwistStripe

open SmallUpper (NoHalt)

private def pulse (d : Int) : Body :=
  [.add d, .move (-1), .add (-d), .move (-1), .dynCall 1, .move 1, .move 1]

private def body (d : Int) : Body := [.move 1, .dynCall 1, .move (-1)] ++ pulse d

private def frame (d : Int) : Body := .schedMove 1 :: .move (-1) :: pulse d

private def frames (d : Int) : Nat → Body
  | 0 => []
  | n + 1 => frame d ++ frames d n

private theorem frames_snoc (d : Int) (n : Nat) :
    frames d n ++ frame d = frames d (n + 1) := by
  induction n with
  | zero => simp [frames]
  | succ n ih => simp only [frames, List.append_assoc, ih]

private def marked (left pivot a : Int) : Prop :=
  (left ≤ a ∧ a ≤ pivot ∧ (a - left) % 2 = 0) ∨
    (pivot < a + 1 ∧ a + 1 ≤ 0 ∧ (a + 1 - left) % 2 = 0)

private instance (left pivot a : Int) : Decidable (marked left pivot a) := by
  unfold marked
  infer_instance

/-- The nonzero marks to the right of `pivot` have already moved one cell left. -/
private def stripe (d left pivot counter : Int) : Tape :=
  fun a => if a = 0 then counter else if a < 0 ∧ marked left pivot a then -d else 0

private theorem stripe_zero (d left pivot counter : Int) : stripe d left pivot counter 0 = counter := by
  simp [stripe]

private theorem stripe_right {d left pivot counter a : Int} (ha : 0 < a) :
    stripe d left pivot counter a = 0 := by
  simp [stripe, show a ≠ 0 by omega, show ¬ a < 0 by omega]

private theorem stripe_mark {d left pivot counter a : Int} (ha : a < 0) (hm : marked left pivot a) :
    stripe d left pivot counter a = -d := by
  simp [stripe, show a ≠ 0 by omega, ha, hm]

private theorem stripe_blank {d left pivot counter a : Int} (ha : a < 0) (hm : ¬ marked left pivot a) :
    stripe d left pivot counter a = 0 := by
  simp [stripe, show a ≠ 0 by omega, hm]

private theorem stripe_initial (d : Int) : stripe d 0 0 0 = Tape.zero := by
  funext a
  by_cases ha : a < 0
  · rw [stripe_blank ha (by unfold marked; omega)]
    rfl
  · by_cases hz : a = 0
    · subst a; rfl
    · rw [stripe_right (by omega)]
      rfl

private theorem stripe_near_top (d left h counter : Int) (hh : h = 0 ∨ h = -1)
    (hp : (h - left) % 2 = 0) : stripe d left 0 counter = stripe d left h counter := by
  funext a
  by_cases ha : a < 0
  · have hm : marked left 0 a ↔ marked left h a := by unfold marked; omega
    simp [stripe, hm]
  · simp [stripe, ha]

private theorem stripe_finished (d left counter : Int) :
    stripe d left (left - 2) counter = stripe d (left - 1) 0 counter := by
  funext a
  by_cases ha : a < 0
  · have hm : marked left (left - 2) a ↔ marked (left - 1) 0 a := by unfold marked; omega
    simp [stripe, hm]
  · simp [stripe, ha]

private theorem stripe_write {d left h counter : Int} (hl : left ≤ h) (hh : h ≤ 0)
    (hp : (h - left) % 2 = 0) :
    ((stripe d left h counter).add h d).add (h - 1) (-d) =
      stripe d left (h - 2) (if h = 0 then counter + d else counter) := by
  funext a
  by_cases ha : a = h
  · subst a
    rw [Tape.add_other _ (show h ≠ h - 1 by omega), Tape.add_self]
    by_cases hz : h = 0
    · simp [hz, stripe_zero]
    · have hmark : marked left h h := by unfold marked; omega
      have hblank : ¬ marked left (h - 2) h := by unfold marked; omega
      rw [stripe_mark (by omega) hmark, stripe_blank (by omega) hblank]
      omega
  by_cases hb : a = h - 1
  · subst a
    rw [Tape.add_self, Tape.add_other _ ha, stripe_blank (by omega), stripe_mark (by omega)]
    · omega
    · unfold marked; omega
    · unfold marked; omega
  rw [Tape.add_other _ hb, Tape.add_other _ ha]
  by_cases hz : a = 0
  · subst a
    simp [stripe_zero, show h ≠ 0 by omega]
  · by_cases hn : a < 0
    · have hm : marked left h a ↔ marked left (h - 2) a := by unfold marked; omega
      simp [stripe, hz, hn, hm]
    · simp [stripe, hz, hn]

private theorem enter {d : Int} {t : Tape} {h : Int} (rest : Body)
    (hs : t h = 0) (hg : t (h + 1) ≠ 0) :
    Steps [body d] ⟨t, h, .dynCall 1 :: rest⟩ ⟨t, h + 1, body d ++ .schedMove 1 :: rest⟩ :=
  Steps.dynCall_enter t h 1 0 (body d) rest hs hg (by rfl)

private theorem skip {d : Int} {t : Tape} {h : Int} (rest : Body)
    (hs : t (h + 1) = 0 ∨ t h ≠ 0) :
    Steps [body d] ⟨t, h, .dynCall 1 :: rest⟩ ⟨t, h, rest⟩ := by
  have hstep : step [body d] ⟨t, h, .dynCall 1 :: rest⟩ =
      some ⟨t, h + 1, .schedMove 1 :: rest⟩ := by
    rcases hs with hz | hn
    · simp [step, hz]
    · by_cases hk : 0 ≤ t h
      · have hk' : 1 ≤ (t h).toNat := by omega
        have ha : getProc? [body d] (t h).toNat = none := List.getElem?_eq_none (by simpa using hk')
        simp [step, hk, ha]
      · simp [step, hk]
  apply (Steps.single hstep).trans
  simpa using (Steps.schedMove_step (procs := [body d]) t (h + 1) 1 rest)

/-- Each call to the right passes over a blank cell to the next mark. -/
private theorem climb (d left top counter : Int) (hd : d ≠ 0) (hc : counter ≠ 0) (ht : top ≤ 0)
    (hp : (top - left) % 2 = 0) (n : Nat) (hl : left ≤ top - 2 * (n : Int)) (rest : Body) :
    Steps [body d] ⟨stripe d left 0 counter, top - 2 * (n : Int), body d ++ rest⟩
      ⟨stripe d left 0 counter, top, body d ++ frames d n ++ rest⟩ := by
  induction n generalizing rest with
  | zero => simp [frames]; exact Steps.refl _ _
  | succ n ih =>
    let t := stripe d left 0 counter
    let h := top - 2 * ((n + 1 : Nat) : Int)
    have he : h + 1 + 1 = top - 2 * (n : Int) := by dsimp [h]; omega
    have hb : t (h + 1) = 0 := stripe_blank (by dsimp [h]; omega)
      (by dsimp [h]; unfold marked; omega)
    have hg : t (h + 1 + 1) ≠ 0 := by
      change stripe d left 0 counter (h + 1 + 1) ≠ 0
      by_cases hz : h + 1 + 1 = 0
      · rw [hz, stripe_zero]; exact hc
      · have ha : h + 1 + 1 < 0 := by omega
        rw [stripe_mark ha (by dsimp [h]; unfold marked; omega)]
        omega
    have hm := Steps.move_step (procs := [body d]) t h 1 (.dynCall 1 :: .move (-1) :: pulse d ++ rest)
    have hcall := enter (d := d) (.move (-1) :: pulse d ++ rest) hb hg
    rw [he] at hcall
    have hnext := ih (by dsimp [h] at hl; omega) (frame d ++ rest)
    have hnext' : Steps [body d]
        ⟨t, top - 2 * (n : Int), body d ++ .schedMove 1 :: .move (-1) :: (pulse d ++ rest)⟩
        ⟨t, top, body d ++ frames d (n+1) ++ rest⟩ := by
      simpa only [frame, List.cons_append, List.append_assoc, ← frames_snoc] using hnext
    exact hm.trans (hcall.trans hnext')

private theorem beginPulse (d : Int) (t : Tape) (h : Int) (rest : Body) (hz : t (h + 1 + 1) = 0) :
    Steps [body d] ⟨t, h, body d ++ rest⟩ ⟨t, h, pulse d ++ rest⟩ := by
  apply Steps.trans (Steps.move_step t h 1 _)
  apply Steps.trans (skip (.move (-1) :: pulse d ++ rest) (Or.inl hz))
  have hm := Steps.move_step (procs := [body d]) t (h + 1) (-1) (pulse d ++ rest)
  rwa [show h + 1 + (-1) = h by omega] at hm

private theorem resumePulse (d : Int) (t : Tape) (h : Int) (rest : Body) :
    Steps [body d] ⟨t, h, frame d ++ rest⟩ ⟨t, h - 2, pulse d ++ rest⟩ := by
  apply Steps.trans (Steps.schedMove_step t h 1 _)
  have hm := Steps.move_step (procs := [body d]) t (h - (1 : Nat)) (-1) (pulse d ++ rest)
  rwa [show h - (1 : Nat) + (-1) = h - 2 by omega] at hm

private theorem writePulse (d left h counter : Int) (hl : left ≤ h) (hh : h ≤ 0)
    (hp : (h - left) % 2 = 0) (rest : Body) :
    Steps [body d] ⟨stripe d left h counter, h, pulse d ++ rest⟩
      ⟨stripe d left (h - 2) (if h = 0 then counter + d else counter), h - 2,
        .dynCall 1 :: .move 1 :: .move 1 :: rest⟩ := by
  apply Steps.trans (Steps.add_step _ h d _)
  apply Steps.trans (Steps.move_step _ h (-1) _)
  rw [show h + (-1) = h - 1 by omega]
  apply Steps.trans (Steps.add_step _ (h - 1) (-d) _)
  rw [← stripe_write hl hh hp]
  simpa [show h - 1 + (-1) = h - 2 by omega] using
    Steps.move_step (procs := [body d]) _ (h - 1) (-1) (.dynCall 1 :: .move 1 :: .move 1 :: rest)

/-- The pulse moves one mark left per frame. The final pulse calls into the new leftmost mark. -/
private theorem descend (d left : Int) (hd : d ≠ 0) (n : Nat) (h counter : Int)
    (hl : h = left + 2 * (n : Int)) (hh : h ≤ 0) (rest : Body) :
    ∃ tail, Steps [body d] ⟨stripe d left h counter, h, pulse d ++ frames d n ++ rest⟩
      ⟨stripe d (left - 1) 0 (if h = 0 then counter + d else counter), left - 1, body d ++ tail⟩ := by
  induction n generalizing h counter with
  | zero =>
    simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero, frames] at hl ⊢
    subst h
    let v := if left = 0 then counter + d else counter
    let t := stripe d left (left - 2) v
    have hwrite := writePulse d left left counter (by omega) hh (by omega) rest
    have hselector : t (left - 2) = 0 := stripe_blank (by omega) (by unfold marked; omega)
    have hguard : t (left - 2 + 1) ≠ 0 := by
      change stripe d left (left - 2) v (left - 2 + 1) ≠ 0
      rw [stripe_mark (by omega) (by unfold marked; omega)]
      omega
    have hcall := enter (d := d) (.move 1 :: .move 1 :: rest) hselector hguard
    rw [show left - 2 + 1 = left - 1 by omega] at hcall
    have hrun := hwrite.trans hcall
    dsimp only [t] at hrun
    rw [stripe_finished] at hrun
    exact ⟨_, hrun⟩
  | succ n ih =>
    let v := if h = 0 then counter + d else counter
    let t := stripe d left (h - 2) v
    have hf := writePulse d left h counter (by omega) hh (by omega) (frames d (n + 1) ++ rest)
    have hselector : t (h - 2) ≠ 0 := by
      change stripe d left (h - 2) v (h - 2) ≠ 0
      rw [stripe_mark (by omega) (by unfold marked; omega)]
      omega
    have hskip := skip (d := d) (.move 1 :: .move 1 :: frames d (n+1) ++ rest) (Or.inr hselector)
    have hm := Steps.move_rights [body d] 2 t (h - 2) (frames d (n + 1) ++ rest)
    rw [show h - 2 + (2 : Nat) = h by omega] at hm
    have hresume : Steps [body d] ⟨t, h, frames d (n + 1) ++ rest⟩
        ⟨t, h - 2, pulse d ++ frames d n ++ rest⟩ := by
      simpa [frames, List.append_assoc] using resumePulse d t h (frames d n ++ rest)
    obtain ⟨tail, ht⟩ := ih (h - 2) v (by omega) (by omega)
    have he : h - 2 ≠ 0 := by omega
    exact ⟨tail, hf.trans (hskip.trans (hm.trans (hresume.trans (by simpa only [he, ite_false] using ht))))⟩

private theorem start (d : Int) (hd : d ≠ 0) :
    ∃ tail, Steps [body d] ⟨Tape.zero, 0, body d⟩ ⟨stripe d (-1) 0 d, -1, body d ++ tail⟩ := by
  have hprefix := beginPulse d Tape.zero 0 [] rfl
  obtain ⟨tail, ht⟩ := descend d 0 hd 0 0 0 (by decide) (by decide) []
  rw [stripe_initial] at ht
  exact ⟨tail, by simpa [frames] using (hprefix.trans ht)⟩

private theorem advance (d : Int) (hd : d ≠ 0) (n k : Nat) (hk : 0 < k) (rest : Body) :
    ∃ (next : Nat) (tail : Body), 0 < next ∧
      Steps [body d] ⟨stripe d (-(n : Int)) 0 (d * k), -(n : Int), body d ++ rest⟩
        ⟨stripe d (-((n + 1 : Nat) : Int)) 0 (d * next), -((n + 1 : Nat) : Int), body d ++ tail⟩ := by
  let left : Int := -(n : Int)
  let v : Int := d * k
  let m := n / 2
  let top := left + 2 * (m : Int)
  have hv : v ≠ 0 := Int.mul_ne_zero hd (by omega)
  have ht : top = 0 ∨ top = -1 := by dsimp [top, left, m]; omega
  have hh : top ≤ 0 := by omega
  have hp : (top - left) % 2 = 0 := by dsimp [top]; omega
  have he : top - 2 * (m : Int) = left := by dsimp [top]; omega
  have hclimb := climb d left top v hd hv hh hp m (by omega) rest
  rw [he] at hclimb
  have htop := beginPulse d (stripe d left 0 v) top (frames d m ++ rest) (stripe_right (by omega))
  obtain ⟨tail, hsweep⟩ := descend d left hd m top v rfl hh rest
  rw [← stripe_near_top d left top v ht hp] at hsweep
  have hprefix : Steps [body d] ⟨stripe d left 0 v, left, body d ++ rest⟩
      ⟨stripe d left 0 v, top, body d ++ (frames d m ++ rest)⟩ := by
    simpa [List.append_assoc] using hclimb
  have hrun := hprefix.trans (htop.trans (by simpa [List.append_assoc] using hsweep))
  have hleft : left - 1 = -((n + 1 : Nat) : Int) := by dsimp [left]; omega
  rw [hleft] at hrun
  by_cases hz : top = 0
  · have hcount : v + d = d * ((k + 1 : Nat) : Int) := by simp [v, Int.natCast_succ, Int.mul_add]
    rw [ite_eq_left hz, hcount] at hrun
    exact ⟨k+1, tail, by omega, hrun⟩
  · rw [ite_eq_right hz] at hrun
    exact ⟨k, tail, hk, hrun⟩

private theorem positiveSteps {p : List Body} {c e : Config} (hs : Steps p c e)
    (hne : c.head ≠ e.head) : ∃ k, StepN p (k + 1) c e := by
  obtain ⟨k, hk⟩ := hs
  cases k with
  | zero => cases hk; exact (hne rfl).elim
  | succ k => exact ⟨k, hk⟩

private theorem noHalt_sign (d : Int) (hd : d ≠ 0) : NoHalt [body d] ⟨Tape.zero, 0, body d⟩ := by
  let I (c : Config) := c = ⟨Tape.zero, 0, body d⟩ ∨ ∃ (n k : Nat) (rest : Body),
    0 < k ∧ c = ⟨stripe d (-(n : Int)) 0 (d * k), -(n : Int), body d ++ rest⟩
  refine @SmallUpper.noHalt_of_invariant [body d] I ?_ ⟨Tape.zero, 0, body d⟩ (Or.inl rfl)
  rintro c (rfl | ⟨n, k, rest, hk, rfl⟩)
  · obtain ⟨tail, hs⟩ := start d hd
    obtain ⟨j, hj⟩ := positiveSteps hs (by change (0 : Int) ≠ -1; decide)
    exact ⟨j, _, hj, Or.inr ⟨1, 1, tail, by decide, by simp⟩⟩
  · obtain ⟨next, tail, hk', hs⟩ := advance d hd n k hk rest
    obtain ⟨j, hj⟩ := positiveSteps hs (by dsimp; omega)
    exact ⟨j, _, hj, Or.inr ⟨n + 1, next, tail, hk', rfl⟩⟩

/-- The bodies `>@<+<-<@>>` and `>@<-<+<@>>`. -/
def bodies : List Body := [body 1, body (-1)]

theorem noHalt {b : Body} (hb : b ∈ bodies) : NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  simp only [bodies, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> exact noHalt_sign _ (by decide)

end Promo.UpperTwistStripe
