import Promo.Shortcuts
import Promo.SmallUpper
import Promo.UpperTwistStripe

namespace Promo.UpperTwist

open SmallUpper (NoHalt)

private inductive Shape where
  | straight (swapped : Bool)
  | lastCall (swapped : Bool)
  | splitCalls (swapped : Bool)

private def Shape.swapped : Shape → Bool
  | .straight b | .lastCall b | .splitCalls b => b

private def leftCall (n : Nat) : Body :=
  List.replicate n (.move (-1)) ++ [.dynCall 1]

private def ending : Shape → Body
  | .straight _ => leftCall 2 ++ [.move 1, .move 1]
  | .lastCall _ => leftCall 2 ++ [.move 1, .dynCall 1]
  | .splitCalls _ => leftCall 1 ++ leftCall 1 ++ [.move 1]

private def updates (shape : Shape) (d : Int) : Body :=
  if shape.swapped then [.move (-1), .add (-d), .move 1, .add d]
  else [.add d, .move (-1), .add (-d), .move 1]

private def body (shape : Shape) (d : Int) : Body :=
  updates shape d ++ .dynCall 1 :: ending shape

private def frame (shape : Shape) : Body := .schedMove 1 :: ending shape

private def frames (shape : Shape) : Nat → Body
  | 0 => []
  | n + 1 => frame shape ++ frames shape n

private theorem frames_snoc (shape : Shape) (n : Nat) :
    frames shape n ++ frame shape = frames shape (n + 1) := by
  induction n with
  | zero => simp [frames]
  | succ n ih => simp only [frames, List.append_assoc, ih]

/-- The nonzero cells are a band of `-d` below zero and a counter at zero. -/
private def band (d left counter : Int) : Tape :=
  fun a => if a = 0 then counter else if left ≤ a ∧ a < 0 then -d else 0

private def gap (d left counter hole : Int) : Tape := (band d left counter).set hole 0

private theorem band_zero (d left counter : Int) : band d left counter 0 = counter := by
  simp [band]

private theorem band_right {d left counter a : Int} (ha : 0 < a) : band d left counter a = 0 := by
  simp [band, show a ≠ 0 by omega, show ¬ a < 0 by omega]

private theorem band_below {d left counter a : Int} (ha : a < left) (hn : a < 0) :
    band d left counter a = 0 := by
  simp [band, show a ≠ 0 by omega, show ¬ left ≤ a by omega]

private theorem band_inside {d left counter a : Int} (hl : left ≤ a) (hn : a < 0) :
    band d left counter a = -d := by
  simp [band, show a ≠ 0 by omega, hl, hn]

private theorem band_ne_zero {d left counter a : Int} (hd : d ≠ 0) (hl : left ≤ a) (hn : a < 0) :
    band d left counter a ≠ 0 := by
  rw [band_inside hl hn]
  omega

private theorem put_gap {d left counter h : Int} (hl : left ≤ h - 1) (hh : h < 0) :
    ((gap d left counter (h - 1)).add h d).add (h - 1) (-d) = gap d left counter h := by
  funext a
  by_cases ha : a = h
  · subst a
    have hn : h ≠ h - 1 := by omega
    simp [gap, Tape.add_other _ hn, Tape.set_other _ hn, band_inside (by omega : left ≤ h) hh]
    omega
  by_cases hb : a = h - 1
  · subst a
    simp [gap, Tape.add_other _ ha, Tape.set_other _ ha, band_inside hl (by omega : h - 1 < 0)]
  simp [gap, Tape.add, Tape.set, ha, hb]

private theorem fill_gap {d left counter : Int} (hl : left ≤ -1) :
    ((gap d left counter (-1)).add 0 d).add (-1) (-d) = band d left (counter + d) := by
  funext a
  by_cases ha : a = 0
  · subst a
    simp [gap, band, Tape.add, Tape.set]
  by_cases hb : a = -1
  · subst a
    simp [gap, band, Tape.add, Tape.set, hl]
  simp [gap, band, Tape.add, Tape.set, ha, hb]

private theorem frontier_gap (d counter : Int) (n : Nat) :
    gap d (-(n : Int) - 1) counter (-(n : Int) - 1) = band d (-(n : Int)) counter := by
  funext a
  by_cases ha : a = -(n : Int) - 1
  · subst a
    simp [gap, band_below (by omega : -(n : Int) - 1 < -(n : Int)) (by omega : -(n : Int) - 1 < 0)]
  have he : -(n : Int) - 1 ≤ a ↔ -(n : Int) ≤ a := by omega
  simp [gap, Tape.set, ha, band, he]

private theorem band_blank (d : Int) : band d 0 0 = Tape.zero := by
  funext a
  simp [band, Tape.zero, show ¬ (0 ≤ a ∧ a < 0) by omega]

private theorem enter {b : Body} {t : Tape} {h : Int} (rest : Body)
    (hs : t h = 0) (hg : t (h + 1) ≠ 0) :
    Steps [b] ⟨t, h, .dynCall 1 :: rest⟩ ⟨t, h + 1, b ++ .schedMove 1 :: rest⟩ :=
  Steps.dynCall_enter t h 1 0 b rest hs hg (by rfl)

private theorem skip {b : Body} {t : Tape} {h : Int} (rest : Body)
    (hs : t (h + 1) = 0 ∨ t h ≠ 0) :
    Steps [b] ⟨t, h, .dynCall 1 :: rest⟩ ⟨t, h, rest⟩ := by
  have hstep : step [b] ⟨t, h, .dynCall 1 :: rest⟩ =
      some ⟨t, h + 1, .schedMove 1 :: rest⟩ := by
    rcases hs with hz | hn
    · simp [step, hz]
    · by_cases hk : 0 ≤ t h
      · have hk' : 1 ≤ (t h).toNat := by omega
        have ha : getProc? [b] (t h).toNat = none := List.getElem?_eq_none (by simpa using hk')
        simp [step, hk, ha]
      · simp [step, hk]
  apply (Steps.single hstep).trans
  simpa using (Steps.schedMove_step (procs := [b]) t (h + 1) 1 rest)

private theorem left_enter {b : Body} {t : Tape} {h : Int} (n : Nat) (rest : Body)
    (hs : t (h - n) = 0) (hg : t (h - n + 1) ≠ 0) :
    Steps [b] ⟨t, h, leftCall n ++ rest⟩ ⟨t, h - n + 1, b ++ .schedMove 1 :: rest⟩ := by
  simpa [leftCall, List.append_assoc] using
    (Steps.move_lefts [b] n t h (.dynCall 1 :: rest)).trans (enter rest hs hg)

private theorem left_skip {b : Body} {t : Tape} {h : Int} (n : Nat) (rest : Body)
    (hs : t (h - n + 1) = 0 ∨ t (h - n) ≠ 0) :
    Steps [b] ⟨t, h, leftCall n ++ rest⟩ ⟨t, h - n, rest⟩ := by
  simpa [leftCall, List.append_assoc] using
    (Steps.move_lefts [b] n t h (.dynCall 1 :: rest)).trans (skip rest hs)

private theorem writes (procs : List Body) (shape : Shape) (t : Tape) (h d : Int) (rest : Body) :
    Steps procs ⟨t, h, updates shape d ++ rest⟩ ⟨(t.add h d).add (h - 1) (-d), h, rest⟩ := by
  have hleft : h + (-1) = h - 1 := by omega
  by_cases hs : shape.swapped = true
  · simp [updates, hs]
    apply Steps.trans (Steps.move_step t h (-1) _)
    rw [hleft]
    apply Steps.trans (Steps.add_step t (h - 1) (-d) _)
    apply Steps.trans (Steps.move_step _ (h - 1) 1 _)
    rw [Int.sub_add_cancel, ← Tape.add_comm t (show h - 1 ≠ h by omega)]
    exact Steps.add_step _ h d rest
  · simp [updates, hs]
    apply Steps.trans (Steps.add_step t h d _)
    apply Steps.trans (Steps.move_step _ h (-1) _)
    rw [hleft]
    apply Steps.trans (Steps.add_step _ (h - 1) (-d) _)
    simpa using Steps.move_step (procs := procs) ((t.add h d).add (h - 1) (-d)) (h - 1) 1 rest

/-- Each recursive call to the right moves the gap one cell and saves one return frame. -/
private theorem climb (shape : Shape) {d left counter : Int} (hd : d ≠ 0) (hc : counter ≠ 0)
    (n : Nat) (hl : left ≤ -(n : Int) - 1) (rest : Body) :
    Steps [body shape d] ⟨gap d left counter (-(n : Int) - 1), -(n : Int), body shape d ++ rest⟩
      ⟨gap d left counter (-1), 0, body shape d ++ frames shape n ++ rest⟩ := by
  induction n generalizing rest with
  | zero => simp [frames]; exact Steps.refl _ _
  | succ n ih =>
    let h : Int := -((n + 1 : Nat) : Int)
    have he : h + 1 = -(n : Int) := by dsimp [h]; omega
    have hl' : left ≤ h - 1 := hl
    have hh : h < 0 := by dsimp [h]; omega
    have hprefix := writes [body shape d] shape (gap d left counter (h - 1)) h d
      (.dynCall 1 :: ending shape ++ rest)
    rw [put_gap hl' hh] at hprefix
    have hguard : gap d left counter h (h + 1) ≠ 0 := by
      rw [gap, Tape.set_other _ (show h + 1 ≠ h by omega)]
      by_cases hg : h + 1 = 0
      · simpa [hg, band_zero] using hc
      · exact band_ne_zero hd (by omega) (by omega)
    have hcall := enter (b := body shape d) (ending shape ++ rest)
      (show gap d left counter h h = 0 by simp [gap]) hguard
    have hnext := ih (by omega) (frame shape ++ rest)
    have hh' : h = -(n : Int) - 1 := by omega
    have hnext' : Steps [body shape d] ⟨gap d left counter h, h + 1, body shape d ++ frame shape ++ rest⟩
        ⟨gap d left counter (-1), 0, body shape d ++ frames shape (n + 1) ++ rest⟩ := by
      simpa only [hh', show -(n : Int) - 1 + 1 = -(n : Int) by omega, ← frames_snoc, List.append_assoc] using hnext
    have hnext'' : Steps [body shape d]
        ⟨gap d left counter h, h + 1, body shape d ++ .schedMove 1 :: (ending shape ++ rest)⟩
        ⟨gap d left counter (-1), 0, body shape d ++ frames shape (n + 1) ++ rest⟩ := by
      simpa only [frame, List.append_assoc, List.cons_append] using hnext'
    have hrun := hprefix.trans (hcall.trans hnext'')
    simpa only [body, List.append_assoc, List.cons_append] using hrun

private theorem top (shape : Shape) {d left counter : Int} (hl : left ≤ -1) (rest : Body) :
    Steps [body shape d] ⟨gap d left counter (-1), 0, body shape d ++ rest⟩
      ⟨band d left (counter + d), 0, ending shape ++ rest⟩ := by
  have hwrite := writes [body shape d] shape (gap d left counter (-1)) 0 d
    (.dynCall 1 :: ending shape ++ rest)
  rw [show (0 : Int) - 1 = -1 by decide] at hwrite
  rw [fill_gap hl] at hwrite
  have hr := hwrite.trans (skip (ending shape ++ rest) (Or.inl (band_right (by omega))))
  simpa only [body, List.append_assoc, List.cons_append] using hr

private def stride : Shape → Int
  | .straight _ => 1
  | .lastCall _ | .splitCalls _ => 2

private def margin (shape : Shape) : Int := 2 - stride shape

/-- When both selectors are inside the band, the ending returns without a call. -/
private theorem ending_skip (shape : Shape) {d left counter h : Int} (hd : d ≠ 0)
    (hl : left ≤ h - 2) (hh : h ≤ 0) (rest : Body) :
    Steps [body shape d] ⟨band d left counter, h, ending shape ++ rest⟩
      ⟨band d left counter, h - stride shape + 1, rest⟩ := by
  let t := band d left counter
  have ha : t (h - (1 : Nat)) ≠ 0 := band_ne_zero hd (by omega) (by omega)
  have hb : t (h - (2 : Nat)) ≠ 0 := band_ne_zero hd (by omega) (by omega)
  cases shape with
  | straight swapped =>
    have hp := left_skip (b := body (.straight swapped) d) 2 ([.move 1, .move 1] ++ rest) (Or.inr hb)
    have hm := Steps.move_rights [body (.straight swapped) d] 2 t (h - (2 : Nat)) rest
    simpa [ending, stride, List.append_assoc] using hp.trans hm
  | lastCall swapped =>
    have hp := left_skip (b := body (.lastCall swapped) d) 2 ([.move 1, .dynCall 1] ++ rest) (Or.inr hb)
    have hm := Steps.move_step (procs := [body (.lastCall swapped) d]) t (h - (2 : Nat)) 1 (.dynCall 1 :: rest)
    have hskip := skip (b := body (.lastCall swapped) d) rest
      (Or.inr (show t (h - (2 : Nat) + 1) ≠ 0 by rwa [show h - (2 : Nat) + 1 = h - (1 : Nat) by omega]))
    simpa [ending, stride, List.append_assoc] using hp.trans (hm.trans hskip)
  | splitCalls swapped =>
    have hp := left_skip (b := body (.splitCalls swapped) d) 1 (leftCall 1 ++ [.move 1] ++ rest) (Or.inr ha)
    have hq := left_skip (b := body (.splitCalls swapped) d) 1 (.move 1 :: rest)
      (Or.inr (show t (h - (1 : Nat) - (1 : Nat)) ≠ 0 by rwa [show h - (1 : Nat) - (1 : Nat) = h - (2 : Nat) by omega]))
    have hm := Steps.move_step (procs := [body (.splitCalls swapped) d]) t (h - (1 : Nat) - (1 : Nat)) 1 rest
    simpa [ending, stride, List.append_assoc, show h - 2 + 1 = h - 1 by omega] using hp.trans (hq.trans hm)

/-- From one cell right of the frontier, each ending enters at the frontier. -/
private theorem ending_enter_from_right (shape : Shape) {d left counter : Int} (hd : d ≠ 0)
    (hl : left < 0) (rest : Body) :
    ∃ tail, Steps [body shape d] ⟨band d left counter, left + 1, ending shape ++ rest⟩
      ⟨band d left counter, left, body shape d ++ tail⟩ := by
  let t := band d left counter
  have hz : t (left + 1 - (2 : Nat)) = 0 := band_below (by omega) (by omega)
  have hg : t left ≠ 0 := band_ne_zero hd (by omega) hl
  have he : left + 1 - (2 : Nat) + 1 = left := by omega
  cases shape with
  | straight swapped =>
    have hp := left_enter (b := body (.straight swapped) d) 2 ([.move 1, .move 1] ++ rest) hz (by rwa [he])
    rw [he] at hp
    exact ⟨_, by simpa [ending, List.append_assoc] using hp⟩
  | lastCall swapped =>
    have hp := left_enter (b := body (.lastCall swapped) d) 2 ([.move 1, .dynCall 1] ++ rest) hz (by rwa [he])
    rw [he] at hp
    exact ⟨_, by simpa [ending, List.append_assoc] using hp⟩
  | splitCalls swapped =>
    have hf : left + 1 - (1 : Nat) = left := by omega
    have hp := left_skip (b := body (.splitCalls swapped) d) 1 (leftCall 1 ++ [.move 1] ++ rest)
      (Or.inr (show t (left + 1 - (1 : Nat)) ≠ 0 by rwa [hf]))
    rw [hf] at hp
    have hq := left_enter (b := body (.splitCalls swapped) d) 1 (.move 1 :: rest)
      (show t (left - (1 : Nat)) = 0 from band_below (by omega) (by omega))
      (show t (left - (1 : Nat) + 1) ≠ 0 by simpa using hg)
    exact ⟨_, by simpa [ending, List.append_assoc] using hp.trans hq⟩

/-- The two-cell returns can also enter from the frontier itself. -/
private theorem ending_enter_from_frontier (shape : Shape) {d left counter : Int} (hd : d ≠ 0)
    (hl : left < 0) (hs : stride shape = 2) (rest : Body) :
    ∃ tail, Steps [body shape d] ⟨band d left counter, left, ending shape ++ rest⟩
      ⟨band d left counter, left, body shape d ++ tail⟩ := by
  let t := band d left counter
  have hz : t (left - (2 : Nat) + 1) = 0 := band_below (by omega) (by omega)
  have hg : t left ≠ 0 := band_ne_zero hd (by omega) hl
  cases shape with
  | straight swapped => simp [stride] at hs
  | lastCall swapped =>
    have hp := left_skip (b := body (.lastCall swapped) d) 2 ([.move 1, .dynCall 1] ++ rest) (Or.inl hz)
    have hm := Steps.move_step (procs := [body (.lastCall swapped) d]) t (left - (2 : Nat)) 1 (.dynCall 1 :: rest)
    have he : left - (2 : Nat) + 1 + 1 = left := by omega
    have hcall := enter (b := body (.lastCall swapped) d) rest hz (by rwa [he])
    rw [he] at hcall
    exact ⟨_, by simpa [ending, List.append_assoc] using hp.trans (hm.trans hcall)⟩
  | splitCalls swapped =>
    have hp := left_enter (b := body (.splitCalls swapped) d) 1 (leftCall 1 ++ [.move 1] ++ rest)
      (show t (left - (1 : Nat)) = 0 from band_below (by omega) (by omega))
      (show t (left - (1 : Nat) + 1) ≠ 0 by simpa using hg)
    exact ⟨_, by simpa [ending, List.append_assoc] using hp⟩

/-- The return frames cover the band. The last of the executed frames calls
    the body again at its leftmost nonzero cell. -/
private theorem sweep (shape : Shape) {d left counter : Int} (hd : d ≠ 0) (hl : left < 0)
    (n : Nat) (h : Int) (hh : h ≤ 0) (hmin : left + margin shape < h)
    (hmax : h - left ≤ (n : Int) * stride shape + margin shape) (rest : Body) :
    ∃ tail, Steps [body shape d] ⟨band d left counter, h, frames shape n ++ rest⟩
      ⟨band d left counter, left, body shape d ++ tail⟩ := by
  induction n generalizing h with
  | zero => simp at hmax; omega
  | succ n ih =>
    let t := band d left counter
    have hpop := Steps.schedMove_step (procs := [body shape d]) t h 1
      (ending shape ++ frames shape n ++ rest)
    have hm : 0 ≤ margin shape := by cases shape <;> simp [margin, stride]
    have hs : 0 < stride shape := by cases shape <;> simp [stride]
    by_cases hnear : h ≤ left + 2
    · by_cases hf : h = left + 2
      · have he : h - (1 : Nat) = left + 1 := by omega
        obtain ⟨tail, ht⟩ := ending_enter_from_right shape hd hl (frames shape n ++ rest)
          (counter := counter)
        rw [he] at hpop
        refine ⟨tail, ?_⟩
        simpa [frames, frame, List.append_assoc] using
          hpop.trans (by simpa [List.append_assoc] using ht)
      · have he : h - (1 : Nat) = left := by omega
        have hs' : stride shape = 2 := by dsimp [margin] at hmin hm; omega
        obtain ⟨tail, ht⟩ := ending_enter_from_frontier shape hd hl hs' (frames shape n ++ rest)
          (counter := counter)
        rw [he] at hpop
        refine ⟨tail, ?_⟩
        simpa [frames, frame, List.append_assoc] using
          hpop.trans (by simpa [List.append_assoc] using ht)
    · have hpass := ending_skip shape hd (h := h - (1 : Nat)) (left := left)
        (counter := counter) (by omega) (by omega) (frames shape n ++ rest)
      rw [show h - (1 : Nat) - stride shape + 1 = h - stride shape by omega] at hpass
      have hl' : left + margin shape < h - stride shape := by dsimp [margin]; omega
      have hh' : h - stride shape - left ≤ (n : Int) * stride shape + margin shape := by
        simp [Int.natCast_succ, Int.add_mul] at hmax
        omega
      obtain ⟨tail, ht⟩ := ih (h - stride shape) (by omega) hl' hh'
      refine ⟨tail, ?_⟩
      have hpass' : Steps [body shape d]
          ⟨t, h - (1 : Nat), ending shape ++ frames shape n ++ rest⟩
          ⟨t, h - stride shape, frames shape n ++ rest⟩ := by
        simpa [List.append_assoc] using hpass
      simpa [frames, frame, List.append_assoc] using hpop.trans (hpass'.trans ht)

/-- From a blank tape the first call enters the band of length one. -/
private theorem start (shape : Shape) {d : Int} (hd : d ≠ 0) :
    ∃ tail, Steps [body shape d] ⟨Tape.zero, 0, body shape d⟩
      ⟨band d (-1) d, -1, body shape d ++ tail⟩ := by
  have htop := top shape (d := d) (counter := 0) (left := -1) (by decide) []
  have he : gap d (-1) 0 (-1) = Tape.zero := by
    simpa [band_blank] using frontier_gap d 0 0
  rw [he] at htop
  obtain ⟨tail, ht⟩ := ending_enter_from_right shape (counter := d) hd (by omega : (-1 : Int) < 0) []
  refine ⟨tail, ?_⟩
  exact (by simpa using htop : Steps [body shape d] ⟨Tape.zero, 0, body shape d⟩
    ⟨band d (-1) d, 0, ending shape ++ []⟩).trans ht

/-- Moving right, writing at zero, and unwinding grow the tape band by one cell. -/
private theorem advance (shape : Shape) {d : Int} (hd : d ≠ 0) (n k : Nat)
    (hn : 0 < n) (hk : 0 < k) (rest : Body) :
    ∃ tail, Steps [body shape d] ⟨band d (-(n : Int)) (d * k), -(n : Int), body shape d ++ rest⟩
      ⟨band d (-((n + 1 : Nat) : Int)) (d * ((k + 1 : Nat) : Int)),
        -((n + 1 : Nat) : Int), body shape d ++ tail⟩ := by
  let left : Int := -(n : Int) - 1
  let v : Int := d * k
  have hv : v ≠ 0 := Int.mul_ne_zero hd (by omega)
  have hclimb := climb shape hd hv n (left := left) (by dsimp [left]; omega) rest
  have he : gap d left v (-(n : Int) - 1) = band d (-(n : Int)) v := frontier_gap d v n
  rw [he] at hclimb
  have htop := top shape (d := d) (counter := v) (left := left)
    (by dsimp [left]; omega) (frames shape n ++ rest)
  have hskip := ending_skip shape hd (left := left) (counter := v+d) (h := 0)
    (by dsimp [left]; omega) (by omega) (frames shape n ++ rest)
  let h : Int := 0 - stride shape + 1
  have hmin : left + margin shape < h := by dsimp [left, margin, h]; omega
  have hh : h ≤ 0 := by cases shape <;> simp [h, stride]
  have hmax : h - left ≤ (n : Int) * stride shape + margin shape := by
    cases shape <;> simp [h, left, stride, margin] <;> omega
  obtain ⟨tail, ht⟩ := sweep shape hd (by dsimp [left]; omega) n h hh hmin hmax rest
    (counter := v + d)
  have habove : Steps [body shape d] ⟨band d (-(n : Int)) v, -(n : Int), body shape d ++ rest⟩
      ⟨gap d left v (-1), 0, body shape d ++ (frames shape n ++ rest)⟩ := by
    simpa [List.append_assoc] using hclimb
  have hr := habove.trans (htop.trans (hskip.trans ht))
  have hleft : left = -((n + 1 : Nat) : Int) := by dsimp [left]; omega
  have hcount : v + d = d * ((k + 1 : Nat) : Int) := by simp [v, Int.natCast_succ, Int.mul_add]
  exact ⟨tail, by simpa only [hleft, hcount, v] using hr⟩

private theorem positiveSteps {p : List Body} {c e : Config} (hs : Steps p c e)
    (hne : c.head ≠ e.head) : ∃ k, StepN p (k + 1) c e := by
  obtain ⟨k, hk⟩ := hs
  cases k with
  | zero => cases hk; exact (hne rfl).elim
  | succ k => exact ⟨k, hk⟩

private theorem noHalt_shape (shape : Shape) {d : Int} (hd : d ≠ 0) :
    NoHalt [body shape d] ⟨Tape.zero, 0, body shape d⟩ := by
  let b := body shape d
  let I (c : Config) := c = ⟨Tape.zero, 0, b⟩ ∨ ∃ (n k : Nat) (rest : Body),
    0 < n ∧ 0 < k ∧ c = ⟨band d (-(n : Int)) (d * k), -(n : Int), b ++ rest⟩
  refine @SmallUpper.noHalt_of_invariant [b] I ?_ ⟨Tape.zero, 0, b⟩ (Or.inl rfl)
  rintro c (rfl | ⟨n, k, rest, hn, hk, rfl⟩)
  · obtain ⟨tail, hs⟩ := start shape hd
    obtain ⟨j, hj⟩ := positiveSteps hs (by change (0 : Int) ≠ -1; decide)
    exact ⟨j, _, hj, Or.inr ⟨1, 1, tail, by decide, by decide, by simp [b]⟩⟩
  · obtain ⟨tail, hs⟩ := advance shape hd n k hn hk rest
    obtain ⟨j, hj⟩ := positiveSteps hs (by dsimp; omega)
    exact ⟨j, _, hj, Or.inr ⟨n + 1, k + 1, tail, by omega, by omega, rfl⟩⟩

/-- The band-growing bodies, including both signs and the two orders of the initial writes. -/
def bodies : List Body :=
  [body (.straight false) 1, body (.straight false) (-1),
   body (.lastCall false) 1, body (.lastCall false) (-1),
   body (.splitCalls false) 1, body (.splitCalls false) (-1),
   body (.straight true) 1, body (.straight true) (-1),
   body (.lastCall true) 1, body (.lastCall true) (-1),
   body (.splitCalls true) 1, body (.splitCalls true) (-1)] ++ UpperTwistStripe.bodies

theorem noHalt {b : Body} (hb : b ∈ bodies) : NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  rw [bodies, List.mem_append] at hb
  rcases hb with hb | hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact noHalt_shape _ (by decide)
  · exact UpperTwistStripe.noHalt hb

end Promo.UpperTwist
