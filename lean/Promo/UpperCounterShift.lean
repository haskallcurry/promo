import Promo.UpperCounter

namespace Promo.UpperCounterShift

open SmallUpper (NoHalt)
open UpperCounter (signed signed_add signed_eq_zero signed_involutive signed_zero call skipCall)

private def front (positive : Bool) : Body :=
  [.move 1, .add (signed positive 1), .dynCall 1]

private def finish (positive : Bool) : Body :=
  [.move (-1), .move (-1), .add (signed positive (-1)), .move (-1), .dynCall 1, .move 1, .move 1]

/-- The body of `>+@<<-<@>>` or its sign inverse. -/
def body (positive : Bool) : Body := front positive ++ finish positive

private theorem frontSkip {positive : Bool} (t : Tape) (h : Int)
    (hr : t (h + 1) + signed positive 1 ≠ 0) :
    StepN [body positive] 4 ⟨t, h, front positive⟩
      ⟨t.add (h + 1) (signed positive 1), h + 1, []⟩ :=
  .tail rfl (.tail rfl (skipCall [] (Or.inr (by simpa using hr))))

private theorem finishWrite (positive : Bool) (t : Tape) (h : Int) :
    StepN [body positive] 4 ⟨t, h + 1, finish positive⟩
      ⟨t.add (h - 1) (signed positive (-1)), h - 2, [.dynCall 1, .move 1, .move 1]⟩ := by
  have haddr : h + 1 + (-1) + (-1) = h - 1 := by omega
  exact .tail rfl (.tail rfl (.tail rfl (.single (by
    simp [step, haddr, show h - 1 + (-1) = h - 2 by omega]))))

private theorem finishSkip {positive : Bool} (t : Tape) (h : Int) (hl : t (h - 2) ≠ 0) :
    StepN [body positive] 8 ⟨t, h + 1, finish positive⟩
      ⟨t.add (h - 1) (signed positive (-1)), h, []⟩ := by
  let u := t.add (h - 1) (signed positive (-1))
  have hus : u (h - 2) ≠ 0 := by
    simpa [u, Tape.add_other _ (show h - 2 ≠ h - 1 by omega)] using hl
  exact ((finishWrite positive t h).trans (skipCall [.move 1, .move 1] (Or.inr hus))).trans
    (.tail rfl (.single (by simp [step, show h - 2 + 1 + 1 = h by omega])))

private def deferred : Body := [.schedMove 1, .move 1, .move 1]

private theorem finishEnter {positive : Bool} (t : Tape) (h : Int)
    (hl : t (h - 2) = 0) (hp : t (h - 1) = 0) :
    StepN [body positive] 5 ⟨t, h + 1, finish positive⟩
      ⟨t.add (h - 1) (signed positive (-1)), h - 1, body positive ++ deferred⟩ := by
  let u := t.add (h - 1) (signed positive (-1))
  have hus : u (h - 2) = 0 :=
    (Tape.add_other _ (by omega) _).trans hl
  have hug : u (h - 1) ≠ 0 := by simp [u, hp]
  have ha : h - 2 + (1 : Nat) = h - 1 := by omega
  have hc := call (body := body positive) (rest := [.move 1, .move 1]) hus (n := 1) (by rwa [ha])
  rw [ha] at hc
  exact (finishWrite positive t h).trans (StepN.single hc)

private structure RightRegion (positive : Bool) (t : Tape) (h : Int) : Prop where
  block : ∀ a, h ≤ a → a < 0 → t a = signed positive (-1)
  edge : ∀ a, 0 ≤ a → a ≤ 1 → 0 < signed positive (t a)

/-- The initial three instructions clear alternate cells down the call chain.
Each returning invocation fills its preceding cell and returns to its entry
head. Completing this prefix leaves the negative block as it was. -/
private theorem frontSpec (positive : Bool) (t : Tape) (h : Int) (hh : h ≤ 0)
    (hr : RightRegion positive t h) :
    ∃ u, Steps [body positive] ⟨t, h, front positive⟩ ⟨u, h + 1, []⟩ ∧
      (∀ a, a < 0 → u a = t a) ∧ RightRegion positive u h := by
  let u := t.add (h + 1) (signed positive 1)
  by_cases hb : -1 ≤ h
  · have hs : signed positive (u (h + 1)) = signed positive (t (h + 1)) + 1 := by
      simp [u, signed_add]
    have hp : 0 < signed positive (u (h + 1)) := by
      have he := hr.edge (h + 1) (by omega) (by omega)
      omega
    have ho : t (h + 1) + signed positive 1 ≠ 0 := by
      intro hzero
      have hu : u (h + 1) = 0 := by simpa [u] using hzero
      simp [hu] at hp
    have hu_neg (a : Int) (ha : a < 0) : u a = t a := Tape.add_other _ (by omega) _
    refine ⟨u, ⟨4, frontSkip t h ho⟩, hu_neg, ⟨?_, ?_⟩⟩
    · intro a ha han
      exact (hu_neg a han).trans (hr.block a ha han)
    · intro a ha ha'
      by_cases he : a = h + 1
      · simpa only [he] using hp
      · simpa [u, Tape.add_other _ he] using hr.edge a ha ha'
  · have hc : u (h + 1) = 0 := by
      rw [show u (h + 1) = t (h + 1) + signed positive 1 from Tape.add_self ..,
        hr.block _ (by omega) (by omega)]
      cases positive <;> decide
    have hg : u (h + 2) ≠ 0 := by
      rw [show u (h + 2) = t (h + 2) from Tape.add_other _ (by omega) _]
      by_cases hlt : h + 2 < 0
      · simp [hr.block _ (by omega) hlt]
      · have hp := hr.edge (h + 2) (by omega) (by omega)
        intro hz
        simp [hz] at hp
    have hr' : RightRegion positive u (h + 2) := by
      constructor
      · intro a ha hn
        rw [show u a = t a from Tape.add_other _ (by omega) _]
        exact hr.block a (by omega) hn
      · intro a ha ha'
        rw [show u a = t a from Tape.add_other _ (by omega) _]
        exact hr.edge a ha ha'
    obtain ⟨v, hrec, hv_neg, hv_region⟩ := frontSpec positive u (h + 2) (by omega) hr'
    have hsv : v (h + 2 - 2) ≠ 0 := by
      have hv : v h = u h := hv_neg h (by omega)
      rw [show h + 2 - 2 = h by omega, hv, show u h = t h from Tape.add_other _ (by omega) _,
        hr.block h (by omega) (by omega)]
      simp
    let w := v.add (h + 2 - 1) (signed positive (-1))
    have hfinish : Steps [body positive] ⟨v, h + 2 + 1, finish positive⟩ ⟨w, h + 2, []⟩ :=
      ⟨8, finishSkip v (h + 2) hsv⟩
    have hshift : h + 1 + (1 : Nat) = h + 2 := by omega
    have hcall := call (body := body positive) (rest := []) hc (n := 1) (by rwa [hshift])
    rw [hshift] at hcall
    have henter : Steps [body positive] ⟨t, h, front positive⟩
        ⟨u, h + 2, body positive ++ [.schedMove 1]⟩ :=
      ⟨3, .tail rfl (.tail rfl (.single hcall))⟩
    have hexit : Steps [body positive] ⟨w, h + 2, [.schedMove 1]⟩ ⟨w, h + 1, []⟩ :=
      Steps.single (by simp [step, show h + 2 - 1 = h + 1 by omega])
    have hw_neg (a : Int) (ha : a < 0) : w a = t a := by
      by_cases he : a = h + 1
      · subst a
        rw [show w (h + 1) =
          v (h + 1) + signed positive (-1) from by simp [w, show h + 2 - 1 = h + 1 by omega],
          hv_neg _ ha, hc, hr.block _ (by omega) ha, Int.zero_add]
      · rw [show w a = v a from Tape.add_other _ (by omega) _, hv_neg a ha,
          show u a = t a from Tape.add_other _ he _]
    refine ⟨w, henter.trans (((hrec.frame_nil _).trans (hfinish.frame_nil _)).trans hexit),
      hw_neg, ⟨?_, ?_⟩⟩
    · intro a ha hneg
      exact (hw_neg a hneg).trans (hr.block a ha hneg)
    · intro a ha ha'
      rw [show w a = v a from Tape.add_other _ (by omega) _]
      exact hv_region.edge a ha ha'
termination_by (-h).toNat

private theorem extendBlock (positive : Bool) (t : Tape) (h : Int) (hh : h ≤ 0)
    (hr : RightRegion positive t h) (hl : ∀ a, a < h → t a = 0) (tail : Body) :
    ∃ k u, StepN [body positive] (k + 1) ⟨t, h, body positive ++ tail⟩
      ⟨u, h - 1, body positive ++ (deferred ++ tail)⟩ ∧
      RightRegion positive u (h - 1) ∧ (∀ a, a < h - 1 → u a = 0) := by
  obtain ⟨v, ⟨k, hfront⟩, hv_neg, hv_region⟩ := frontSpec positive t h hh hr
  have hv_blank (a : Int) (ha : a < h) : v a = 0 := (hv_neg a (by omega)).trans (hl a ha)
  have hfinish := finishEnter (positive := positive) v h (hv_blank _ (by omega)) (hv_blank _ (by omega))
  let u := v.add (h - 1) (signed positive (-1))
  refine ⟨k + 4, u, ?_, ⟨?_, ?_⟩, ?_⟩
  · simpa [body, List.append_assoc] using (hfront.frame (finish positive)).trans hfinish |>.frame tail
  · intro a ha han
    by_cases hz : a = h - 1
    · subst a
      simp [u, hv_blank _ (by omega : h - 1 < h)]
    · rw [show u a = v a from Tape.add_other _ hz _]
      exact hv_region.block a (by omega) han
  · intro a ha ha'
    rw [show u a = v a from Tape.add_other _ (by omega) _]
    exact hv_region.edge a ha ha'
  · intro a ha
    exact (Tape.add_other _ (by omega) _).trans (hv_blank a (by omega))

/-- After an initial two calls, the negative block extends indefinitely to the left. -/
theorem noHalt (positive : Bool) : NoHalt [body positive] ⟨Tape.zero, 0, body positive⟩ := by
  let t1 := (Tape.zero.add 1 (signed positive 1)).add (-1) (signed positive (-1))
  let t2 := (t1.add 0 (signed positive 1)).add (-2) (signed positive (-1))
  have h1 : StepN [body positive] 9 ⟨Tape.zero, 0, body positive⟩
      ⟨t1, -1, body positive ++ deferred⟩ := by
    exact ((frontSkip (positive := positive) Tape.zero 0 (by simp [Tape.zero])).frame
      (finish positive)).trans (finishEnter _ 0 rfl rfl)
  have h2 : StepN [body positive] 9 ⟨t1, -1, body positive⟩
      ⟨t2, -2, body positive ++ deferred⟩ := by
    exact ((frontSkip (positive := positive) t1 (-1) (by simp [t1, Tape.add, Tape.zero])).frame
      (finish positive)).trans (finishEnter _ (-1) rfl rfl)
  let I (c : Config) : Prop := c.head ≤ 0 ∧ RightRegion positive c.tape c.head ∧
    (∀ a, a < c.head → c.tape a = 0) ∧ ∃ tail, c.pending = body positive ++ tail
  have hnext : NoHalt [body positive] ⟨t2, -2, (body positive ++ deferred) ++ deferred⟩ := by
    refine @SmallUpper.noHalt_of_invariant [body positive] I ?_ _ ?_
    · rintro ⟨t, h, pending⟩ ⟨hh, hr, hl, tail, hpending⟩
      change h ≤ 0 at hh
      change pending = body positive ++ tail at hpending
      subst pending
      obtain ⟨k, u, hrun, hregion, hblank⟩ := extendBlock positive t h hh hr hl tail
      exact ⟨k, _, hrun, by change h - 1 ≤ 0; omega, hregion, hblank, ⟨_, rfl⟩⟩
    · change (-2 : Int) ≤ 0 ∧ RightRegion positive t2 (-2) ∧
        (∀ a, a < -2 → t2 a = 0) ∧ ∃ tail, (body positive ++ deferred) ++ deferred = body positive ++ tail
      refine ⟨by decide, ⟨?_, ?_⟩, ?_, ⟨deferred ++ deferred, List.append_assoc ..⟩⟩
      · intro a ha ha'
        have hcases : a = -2 ∨ a = -1 := by omega
        rcases hcases with rfl | rfl <;> simp [t2, t1, Tape.add, Tape.zero]
      · intro a ha ha'
        have hcases : a = 0 ∨ a = 1 := by omega
        rcases hcases with rfl | rfl <;> simp [t2, t1, Tape.add, Tape.zero]
      · intro a ha
        simp [t2, t1, Tape.add, Tape.zero, show a ≠ -2 by omega, show a ≠ -1 by omega,
          show a ≠ 0 by omega, show a ≠ 1 by omega]
  intro n c hc
  exact UpperCounter.noHalt_after (h1.trans (h2.frame deferred)) hnext hc

end Promo.UpperCounterShift
