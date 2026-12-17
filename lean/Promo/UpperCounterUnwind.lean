import Promo.UpperCounter

namespace Promo.UpperCounterUnwind

open SmallUpper (NoHalt)
open UpperCounter (signed signed_add signed_eq_zero signed_involutive signed_zero call skipCall)

/-- The nonzero cells are a band ending at `-1`, with `holes` alternate cells
cleared from the left. A call may also leave one isolated mark two cells left
of the band. -/
private def band (positive : Bool) (left : Int) (holes : Nat) (spur : Bool) : Tape :=
  fun a => if (left ≤ a ∧ a < 0 ∧ ¬(a < left + 2 * (holes : Int) ∧ (a - left) % 2 = 1)) ∨
    (spur = true ∧ a = left - 2) then signed positive (-1) else 0

private theorem band_mark {positive : Bool} {left a : Int} {holes : Nat} {spur : Bool}
    (ha : left ≤ a) (hn : a < 0) (hh : a ≥ left + 2 * (holes : Int) ∨ (a - left) % 2 = 0) :
    band positive left holes spur a = signed positive (-1) := by
  have h : ¬(a < left + 2 * (holes : Int) ∧ (a - left) % 2 = 1) := by omega
  simp [band, ha, hn, h]

private theorem band_zero_left {positive : Bool} {left a : Int} {holes : Nat} {spur : Bool}
    (ha : a < left) (hs : spur = false ∨ a ≠ left - 2) : band positive left holes spur a = 0 := by
  have hh : ¬(spur = true ∧ a = left - 2) := by
    rcases hs with rfl | hs
    · simp
    · simp [hs]
  simp [band, show ¬left ≤ a by omega, hh]

private theorem band_zero_right {positive : Bool} {left a : Int} {holes : Nat} {spur : Bool}
    (hl : left ≤ 0) (ha : 0 ≤ a) : band positive left holes spur a = 0 := by
  simp [band, show ¬a < 0 by omega, show a ≠ left - 2 by omega]

private theorem band_erase (positive : Bool) (left : Int) (holes : Nat) (spur : Bool)
    (hn : left + 2 * (holes : Int) + 1 < 0) :
    let x := left + 2 * (holes : Int) + 1
    (band positive left holes spur).add x (signed positive 1) = band positive left (holes + 1) spur := by
  let x := left + 2 * (holes : Int) + 1
  have hh : (x - left) % 2 = 1 := by dsimp [x]; omega
  have hz : band positive left (holes + 1) spur x = 0 := by
    have hl : x < left + 2 * ((holes : Int) + 1) := by dsimp [x]; omega
    simp [band, hl, hh, show x ≠ left - 2 by dsimp [x]; omega]
  funext a
  by_cases ha : a = x
  · subst a
    rw [Tape.add_self, band_mark (by omega) hn (Or.inl (by omega)), hz]
    cases positive <;> decide
  · rw [Tape.add_other _ ha]
    have he :
        (a < left + 2 * (holes : Int) ∧ (a - left) % 2 = 1) ↔
        (a < left + 2 * ((holes + 1 : Nat) : Int) ∧ (a - left) % 2 = 1) := by
      dsimp [x] at ha
      omega
    simp only [band, he]

private theorem band_fill (positive : Bool) (left : Int) (holes : Nat) (spur : Bool)
    (hn : left + 2 * (holes : Int) + 1 < 0) :
    let x := left + 2 * (holes : Int) + 1
    (band positive left (holes + 1) spur).add x (signed positive (-1)) = band positive left holes spur := by
  intro x
  rw [← band_erase positive left holes spur hn, Tape.add_add_self]
  have he : signed positive 1 + signed positive (-1) = 0 := by cases positive <;> decide
  rw [he, Tape.add_zero_eq]

private theorem band_full (positive : Bool) (left a : Int) (spur : Bool) :
    band positive left 0 spur a =
      if (left ≤ a ∧ a < 0) ∨ (spur = true ∧ a = left - 2) then signed positive (-1) else 0 := by
  have h : (left ≤ a ∧ a < 0 ∧ ¬(a < left + 2 * ((0 : Nat) : Int) ∧ (a - left) % 2 = 1)) ↔
      (left ≤ a ∧ a < 0) := by omega
  simp only [band, h]

private theorem band_extend (positive : Bool) (left : Int) (hl : left ≤ 0) :
    (band positive left 0 false).add (left - 1) (signed positive (-1)) = band positive (left - 1) 0 false := by
  funext a
  by_cases ha : a = left - 1
  · subst a
    rw [Tape.add_self, band_zero_left (by omega) (Or.inl rfl), Int.zero_add,
      band_mark (by omega) (by omega) (Or.inl (by omega))]
  · rw [Tape.add_other _ ha]
    have he : left ≤ a ↔ left - 1 ≤ a := by omega
    simp [band_full, ← he]

private theorem band_add_spur (positive : Bool) (left : Int) :
    (band positive left 0 false).add (left - 2) (signed positive (-1)) = band positive left 0 true := by
  funext a
  by_cases ha : a = left - 2
  · subst a
    rw [Tape.add_self, band_zero_left (by omega) (Or.inl rfl), Int.zero_add]
    simp [band]
  · rw [Tape.add_other _ ha]
    simp [band, ha]

private theorem band_join_spur (positive : Bool) (left : Int) (hl : left ≤ 0) :
    (band positive left 0 true).add (left - 1) (signed positive (-1)) = band positive (left - 2) 0 false := by
  funext a
  by_cases ha : a = left - 1
  · subst a
    rw [Tape.add_self, band_zero_left (by omega) (Or.inr (by omega)), Int.zero_add,
      band_mark (by omega) (by omega) (Or.inl (by omega))]
  · rw [Tape.add_other _ ha]
    have he : (left ≤ a ∧ a < 0 ∨ a = left - 2) ↔ left - 2 ≤ a ∧ a < 0 := by omega
    simp [band_full, he]

inductive Mode where
  | leftSelector
  | rightSelector
  | earlyRightSelector
  deriving DecidableEq

private def leadingCall (mode : Mode) : Body :=
  if mode = .earlyRightSelector then [.dynCall 1] else []

private def increment (positive : Bool) (mode : Mode) : Body :=
  .move 1 :: leadingCall mode ++ [.add (signed positive 1)]

private def middle (positive : Bool) (mode : Mode) : Body :=
  .add (signed positive (-1)) ::
    (if mode = .leftSelector then [.move (-1), .dynCall 1, .move (-1)]
    else if mode = .rightSelector then [.dynCall 1, .move (-1), .move (-1)]
    else [.move (-1), .move (-1)])

private def finish (positive : Bool) : Body :=
  [.add (signed positive (-1)), .move (-1), .dynCall 1]

private def afterCall (positive : Bool) (mode : Mode) : Body :=
  middle positive mode ++ finish positive

/-- The three alternatives place an optional call before the increment and the
other selector to the left or to the right of the first decrement. -/
def body (positive : Bool) (mode : Mode) : Body :=
  increment positive mode ++ .dynCall 1 :: afterCall positive mode

private def deferred (positive : Bool) (mode : Mode) : Body :=
  .schedMove 1 :: afterCall positive mode

private def frames (positive : Bool) (mode : Mode) : Nat → Body
  | 0 => []
  | n + 1 => deferred positive mode ++ frames positive mode n

private theorem frames_append (positive : Bool) (mode : Mode) (n k : Nat) :
    frames positive mode n ++ frames positive mode k = frames positive mode (n + k) := by
  induction n with
  | zero => simp [frames]
  | succ n ih => simp [frames, Nat.succ_add, List.append_assoc, ih]

private theorem increment_steps (positive : Bool) (mode : Mode) (t : Tape) (h : Int) (rest : Body)
    (hskip : t (h + 2) = 0 ∨ t (h + 1) ≠ 0) :
    Steps [body positive mode] ⟨t, h, increment positive mode ++ rest⟩
      ⟨t.add (h + 1) (signed positive 1), h + 1, rest⟩ := by
  let r := .add (signed positive 1) :: rest
  have hl : Steps [body positive mode] ⟨t, h + 1, leadingCall mode ++ r⟩ ⟨t, h + 1, r⟩ := by
    by_cases hm : mode = .earlyRightSelector
    · have hskip' : t (h + 1 + (1 : Nat)) = 0 ∨ t (h + 1) ≠ 0 := by
        rwa [show h + 1 + (1 : Nat) = h + 2 by omega]
      change Steps [body positive mode] ⟨t, h + 1, (leadingCall mode) ++ r⟩ ⟨t, h + 1, r⟩
      rw [show leadingCall mode = [.dynCall 1] by simp [leadingCall, hm]]
      exact ⟨2, skipCall r (n := 1) hskip'⟩
    · rw [show leadingCall mode = [] by simp [leadingCall, hm]]
      exact Steps.refl _ _
  simpa [increment, r, List.append_assoc] using
    (Steps.move_step t h 1 (leadingCall mode ++ r)).trans (hl.trans (Steps.add_step t (h + 1) _ rest))

private theorem front_enter {positive : Bool} (mode : Mode) (t : Tape) (h : Int)
    (hk : t (h + 1) = signed positive (-1)) (hg : t (h + 2) ≠ 0) :
    Steps [body positive mode] ⟨t, h, body positive mode⟩
      ⟨t.add (h + 1) (signed positive 1), h + 2, body positive mode ++ deferred positive mode⟩ := by
  let u := t.add (h + 1) (signed positive 1)
  have hz : u (h + 1) = 0 := by
    simp only [u, Tape.add_self, hk]
    cases positive <;> decide
  have hu : u (h + 1 + (1 : Nat)) ≠ 0 := by
    rw [show h + 1 + (1 : Nat) = h + 2 by omega, show u (h + 2) = t (h + 2) from
      Tape.add_other _ (by omega) _]
    exact hg
  have hc := call (body := body positive mode) (rest := afterCall positive mode) hz hu
  rw [show h + 1 + (1 : Nat) = h + 2 by omega] at hc
  exact (increment_steps positive mode t h _ (Or.inr (by simp [hk]))).trans (Steps.single hc)

private theorem middle_skip (positive : Bool) (mode : Mode) (t : Tape) (x : Int)
    (hl : mode = .leftSelector → t (x - 1) ≠ 0 ∨ t x + signed positive (-1) = 0)
    (hr : mode ≠ .leftSelector → t x + signed positive (-1) ≠ 0 ∨ t (x + 1) = 0) :
    Steps [body positive mode] ⟨t, x, afterCall positive mode⟩
      ⟨t.add x (signed positive (-1)), x - 2, finish positive⟩ := by
  let u := t.add x (signed positive (-1))
  have hsub : u x = t x + signed positive (-1) := Tape.add_self ..
  by_cases hm : mode = .leftSelector
  · have hguard : x + (-1) + (1 : Nat) = x := by omega
    have hselector : u (x + (-1)) = t (x - 1) := by
      rw [show x + (-1) = x - 1 by omega]
      exact Tape.add_other _ (by omega) _
    have hskip : u (x + (-1) + (1 : Nat)) = 0 ∨ u (x + (-1)) ≠ 0 := by
      rw [hguard, hsub, hselector, or_comm]
      exact hl hm
    have hs : StepN [body positive mode] 5 ⟨t, x, afterCall positive mode⟩
        ⟨u, x - 2, finish positive⟩ := by
      simp only [afterCall, middle, hm, ite_true, List.cons_append, List.nil_append]
      exact .tail rfl (.tail rfl ((skipCall (.move (-1) :: finish positive) hskip).trans
        (.single (by simp [step, show x + (-1) + (-1) = x - 2 by omega]))))
    exact ⟨5, hs⟩
  · by_cases hrm : mode = .rightSelector
    · have hguard : u (x + (1 : Nat)) = t (x + 1) := Tape.add_other _ (by omega) _
      have hskip : u (x + (1 : Nat)) = 0 ∨ u x ≠ 0 := by
        rw [hguard, hsub, or_comm]
        exact hr hm
      have hs : StepN [body positive mode] 5 ⟨t, x, afterCall positive mode⟩
          ⟨u, x - 2, finish positive⟩ := by
        simp only [afterCall, middle, hrm, ite_true, List.cons_append]
        exact .tail rfl ((skipCall _ hskip).trans
          (.tail rfl (.single (by simp [step, show x + (-1) + (-1) = x - 2 by omega]))))
      exact ⟨5, hs⟩
    · have hs : StepN [body positive mode] 3 ⟨t, x, afterCall positive mode⟩
          ⟨u, x - 2, finish positive⟩ := by
        simp only [afterCall, middle, hm, hrm, ite_false, List.cons_append, List.nil_append]
        exact .tail rfl (.tail rfl (.single (by simp [step, u, show x + (-1) + (-1) = x - 2 by omega])))
      exact ⟨3, hs⟩

private theorem finish_skip {positive : Bool} (mode : Mode) (t : Tape) (h : Int)
    (hl : t (h - 1) ≠ 0) :
    Steps [body positive mode] ⟨t, h, finish positive⟩
      ⟨t.add h (signed positive (-1)), h - 1, []⟩ := by
  let u := t.add h (signed positive (-1))
  have hn : u (h - 1) ≠ 0 := by
    rw [show u (h - 1) = t (h - 1) from Tape.add_other _ (by omega) _]
    exact hl
  have hm : step [body positive mode] ⟨u, h, [.move (-1), .dynCall 1]⟩ =
      some ⟨u, h - 1, [.dynCall 1]⟩ := by simp [step, Int.sub_eq_add_neg]
  exact ⟨4, .tail rfl (.tail hm (skipCall [] (Or.inr hn)))⟩

private theorem finish_enter {positive : Bool} (mode : Mode) (t : Tape) (h : Int)
    (hl : t (h - 1) = 0) (hh : t h = 0) :
    Steps [body positive mode] ⟨t, h, finish positive⟩
      ⟨t.add h (signed positive (-1)), h, body positive mode ++ [.schedMove 1]⟩ := by
  let u := t.add h (signed positive (-1))
  have hf : h - 1 + (1 : Nat) = h := by omega
  have hz : u (h - 1) = 0 := (Tape.add_other _ (by omega) _).trans hl
  have hn : u h ≠ 0 := by simp [u, hh]
  have hc := call (body := body positive mode) (rest := []) hz (n := 1) (by rwa [hf])
  rw [hf] at hc
  have hm : step [body positive mode] ⟨u, h, [.move (-1), .dynCall 1]⟩ =
      some ⟨u, h - 1, [.dynCall 1]⟩ := by simp [step, Int.sub_eq_add_neg]
  exact ⟨3, .tail rfl (.tail hm (.single hc))⟩

/-- Each recursive call of the increment clears the next alternate cell. -/
private theorem descend (positive : Bool) (mode : Mode) (left : Int) (spur : Bool)
    (holes count : Nat) (hr : left + 2 * ((holes + count : Nat) : Int) < 0) :
    Steps [body positive mode]
      ⟨band positive left holes spur, left + 2 * (holes : Int), body positive mode⟩
      ⟨band positive left (holes + count) spur, left + 2 * ((holes + count : Nat) : Int),
        body positive mode ++ frames positive mode count⟩ := by
  induction count generalizing holes with
  | zero => simpa [frames] using Steps.refl [body positive mode] _
  | succ k ih =>
    let h := left + 2 * (holes : Int)
    let t := band positive left holes spur
    have hmark : t (h + 1) = signed positive (-1) :=
      band_mark (by dsimp [h]; omega) (by dsimp [h]; omega) (Or.inl (by dsimp [h]; omega))
    have hguard : t (h + 2) ≠ 0 := by
      change band positive left holes spur (h + 2) ≠ 0
      rw [band_mark (by dsimp [h]; omega) (by dsimp [h]; omega) (Or.inl (by dsimp [h]; omega))]
      simp
    have hrun := front_enter mode t h hmark hguard
    have hupdate : t.add (h + 1) (signed positive 1) = band positive left (holes + 1) spur :=
      band_erase positive left holes spur (by omega)
    have hmove : h + 2 = left + 2 * ((holes + 1 : Nat) : Int) := by dsimp [h]; omega
    rw [hupdate, hmove] at hrun
    have hrec := (ih (holes + 1) (by omega)).frame (deferred positive mode)
    have hcount : holes + 1 + k = holes + (k + 1) := by omega
    have hstack : frames positive mode k ++ deferred positive mode = frames positive mode (k + 1) := by
      rw [← frames_append]
      simp [frames]
    simpa only [hcount, List.append_assoc, hstack] using hrun.trans hrec

/-- At the right boundary both calls are skipped. The increment and the first
decrement cancel. -/
private theorem boundary (positive : Bool) (mode : Mode) (left r : Int) (spur : Bool)
    (holes : Nat) (hr : -2 ≤ r ∧ r ≤ 0) (hh : left + 2 * (holes : Int) ≤ r) :
    Steps [body positive mode]
      ⟨band positive left holes spur, r, body positive mode⟩
      ⟨band positive left holes spur, r - 1, finish positive⟩ := by
  let t := band positive left holes spur
  let u := t.add (r + 1) (signed positive 1)
  have hg : t (r + 2) = 0 := band_zero_right (by omega) (by omega)
  have hguard : u (r + 1 + (1 : Nat)) = 0 := by
    rw [show r + 1 + (1 : Nat) = r + 2 by omega, show u (r + 2) = t (r + 2) from
      Tape.add_other _ (by omega) _]
    exact hg
  have hprefix := increment_steps positive mode t r (.dynCall 1 :: afterCall positive mode) (Or.inl hg)
  have hskipA : Steps [body positive mode] ⟨u, r + 1, .dynCall 1 :: afterCall positive mode⟩
      ⟨u, r + 1, afterCall positive mode⟩ :=
    ⟨2, skipCall _ (n := 1) (Or.inl hguard)⟩
  have hcancel : signed positive 1 + signed positive (-1) = 0 := by cases positive <;> decide
  have htape : u.add (r + 1) (signed positive (-1)) = t := by
    simp [u, Tape.add_add_self, hcancel, Tape.add_zero_eq]
  have hu : u (r + 1) + signed positive (-1) = t (r + 1) := by
    rw [← htape, Tape.add_self]
  have hmiddle := middle_skip positive mode u (r + 1) (by
    intro _
    rw [show r + 1 - 1 = r by omega, show u r = t r from Tape.add_other _ (by omega) _, hu]
    by_cases hz : r = 0
    · exact Or.inr (band_zero_right (by omega) (by omega))
    · left
      change band positive left holes spur r ≠ 0
      rw [band_mark (by omega) (by omega) (Or.inl hh)]
      simp) (by
    intro _
    right
    rw [show r + 1 + 1 = r + 2 by omega, show u (r + 2) = t (r + 2) from
      Tape.add_other _ (by omega) _]
    exact hg)
  rw [htape, show r + 1 - 2 = r - 1 by omega] at hmiddle
  exact hprefix.trans (hskipA.trans hmiddle)

private theorem bottom_frame (positive : Bool) (mode : Mode) (left : Int) (spur : Bool) (holes : Nat)
    (hr : -2 ≤ left + 2 * ((holes + 1 : Nat) : Int) ∧ left + 2 * ((holes + 1 : Nat) : Int) < 0) :
    Steps [body positive mode]
      ⟨band positive left (holes + 1) spur, left + 2 * ((holes + 1 : Nat) : Int), body positive mode⟩
      ⟨band positive left holes spur, left + 2 * (holes : Int), []⟩ := by
  let r := left + 2 * ((holes + 1 : Nat) : Int)
  let t := band positive left (holes + 1) spur
  have hpre := boundary positive mode left r spur (holes + 1) (by dsimp [r]; omega) (Int.le_refl _)
  have ha : r - 1 = left + 2 * (holes : Int) + 1 := by dsimp [r]; omega
  have hb : r - 1 - 1 = left + 2 * (holes : Int) := by dsimp [r]; omega
  have hg : t (r - 1 - 1) ≠ 0 := by
    rw [hb]
    change band positive left (holes + 1) spur (left + 2 * (holes : Int)) ≠ 0
    rw [band_mark (by omega) (by omega) (Or.inr (by omega))]
    simp
  have hpost := finish_skip (positive := positive) mode t (r - 1) hg
  have htape : t.add (r - 1) (signed positive (-1)) = band positive left holes spur := by
    rw [ha]
    exact band_fill positive left holes spur (by omega)
  rw [htape, hb] at hpost
  exact hpre.trans hpost

/-- A deferred frame restores two of the erased cells when it stays inside the band. -/
private theorem restore_frame (positive : Bool) (mode : Mode) (left : Int) (spur : Bool) (holes : Nat)
    (hh : left + 2 * ((holes + 2 : Nat) : Int) ≤ 0) :
    Steps [body positive mode]
      ⟨band positive left (holes + 2) spur, left + 2 * ((holes + 2 : Nat) : Int), deferred positive mode⟩
      ⟨band positive left holes spur, left + 2 * (holes : Int), []⟩ := by
  let h := left + 2 * ((holes + 2 : Nat) : Int)
  let x := h - 1
  let t := band positive left (holes + 2) spur
  let u := band positive left (holes + 1) spur
  have hs : Steps [body positive mode] ⟨t, h, deferred positive mode⟩ ⟨t, x, afterCall positive mode⟩ :=
    Steps.single rfl
  have hu : t.add x (signed positive (-1)) = u := by
    rw [show x = left + 2 * ((holes + 1 : Nat) : Int) + 1 by dsimp [x, h]; omega]
    exact band_fill positive left (holes + 1) spur (by omega)
  have hm := middle_skip positive mode t x (by
    intro _
    left
    change band positive left (holes + 2) spur (x - 1) ≠ 0
    rw [band_mark (by dsimp [x, h]; omega) (by dsimp [x, h]; omega) (Or.inr (by dsimp [x, h]; omega))]
    simp) (by
    intro _
    left
    rw [← Tape.add_self t x, hu]
    change band positive left (holes + 1) spur x ≠ 0
    rw [band_mark (by dsimp [x, h]; omega) (by dsimp [x, h]; omega) (Or.inl (by dsimp [x, h]; omega))]
    simp)
  rw [hu] at hm
  have hf := finish_skip (positive := positive) mode u (x - 2) (by
    change band positive left (holes + 1) spur (x - 2 - 1) ≠ 0
    rw [band_mark (by dsimp [x, h]; omega) (by dsimp [x, h]; omega) (Or.inr (by dsimp [x, h]; omega))]
    simp)
  have ht : u.add (x - 2) (signed positive (-1)) = band positive left holes spur := by
    rw [show x - 2 = left + 2 * (holes : Int) + 1 by dsimp [x, h]; omega]
    exact band_fill positive left holes spur (by omega)
  rw [ht, show x - 2 - 1 = left + 2 * (holes : Int) by dsimp [x, h]; omega] at hf
  exact hs.trans (hm.trans hf)

private theorem restore_frames (positive : Bool) (mode : Mode) (left : Int) (spur : Bool)
    (keep pairs k : Nat) (hh : left + 2 * ((keep + 2 * pairs : Nat) : Int) ≤ 0) :
    Steps [body positive mode]
      ⟨band positive left (keep + 2 * pairs) spur, left + 2 * ((keep + 2 * pairs : Nat) : Int),
        frames positive mode (pairs + k)⟩
      ⟨band positive left keep spur, left + 2 * (keep : Int), frames positive mode k⟩ := by
  induction pairs with
  | zero => simpa using Steps.refl [body positive mode] _
  | succ n ih =>
    have hsum : keep + 2 * (n + 1) = (keep + 2 * n) + 2 := by omega
    have hrest := restore_frame positive mode left spur (keep + 2 * n) (by omega)
    have hrun := hrest.frame_nil (frames positive mode (n + k))
    have hn : n + 1 + k = (n + k) + 1 := by omega
    rw [hsum, hn]
    exact hrun.trans (ih (by omega))

private theorem sweep (positive : Bool) (mode : Mode) (left : Int) (spur : Bool)
    (keep pairs : Nat)
    (hr : -2 ≤ left + 2 * ((keep + 2 * pairs + 1 : Nat) : Int) ∧
      left + 2 * ((keep + 2 * pairs + 1 : Nat) : Int) < 0) :
    Steps [body positive mode] ⟨band positive left 0 spur, left, body positive mode⟩
      ⟨band positive left keep spur, left + 2 * (keep : Int),
        frames positive mode (pairs + keep + 1)⟩ := by
  let k := keep + 2 * pairs
  have hdesc := descend positive mode left spur 0 (k + 1) (by simpa [k] using hr.2)
  simp only [Nat.zero_add, Int.natCast_zero, Int.mul_zero, Int.add_zero] at hdesc
  have hbase := (bottom_frame positive mode left spur k hr).frame_nil (frames positive mode (k + 1))
  have hup := restore_frames positive mode left spur keep pairs (pairs + keep + 1) (by omega)
  have hs : pairs + (pairs + keep + 1) = k + 1 := by dsimp [k]; omega
  rw [hs] at hup
  exact hdesc.trans (hbase.trans hup)

private theorem left_frontier_zero (positive : Bool) (left : Int) (hl : left ≤ 0) :
    Steps [body positive .leftSelector]
      ⟨band positive left 0 false, left, deferred positive .leftSelector⟩
      ⟨band positive (left - 1) 0 false, left - 1,
        body positive .leftSelector ++ .schedMove 1 :: .move (-1) :: finish positive⟩ := by
  let t := band positive left 0 false
  let u := band positive (left - 1) 0 false
  let rest := .move (-1) :: finish positive
  have hpre : StepN [body positive .leftSelector] 3 ⟨t, left, deferred positive .leftSelector⟩
      ⟨u, left - 2, .dynCall 1 :: rest⟩ := by
    exact .tail rfl (.tail rfl (.single (by
      simp [step, show left - 1 + (-1) = left - 2 by omega, band_extend positive left hl, t, u, rest])))
  have hz : u (left - 2) = 0 := band_zero_left (by omega) (Or.inl rfl)
  have hn : u (left - 1) ≠ 0 := by
    change band positive (left - 1) 0 false (left - 1) ≠ 0
    rw [band_mark (by omega) (by omega) (Or.inl (by omega))]
    simp
  have hdest : left - 2 + (1 : Nat) = left - 1 := by omega
  have hc := call (body := body positive .leftSelector) (rest := rest) hz (n := 1) (by rwa [hdest])
  rw [hdest] at hc
  exact ⟨4, hpre.trans (StepN.single hc)⟩

private theorem left_frontier_one (positive : Bool) (left : Int) (hl : left + 2 ≤ 0) :
    Steps [body positive .leftSelector]
      ⟨band positive left 1 false, left + 2, deferred positive .leftSelector⟩
      ⟨band positive (left - 1) 0 false, left - 1, body positive .leftSelector ++ [.schedMove 1]⟩ := by
  let t := band positive left 1 false
  let u := band positive left 0 false
  have hpre : Steps [body positive .leftSelector] ⟨t, left + 2, deferred positive .leftSelector⟩
      ⟨t, left + 1, afterCall positive .leftSelector⟩ :=
    Steps.single (by simp [step, deferred, show left + 2 - 1 = left + 1 by omega])
  have hm := middle_skip positive .leftSelector t (left + 1) (by
    intro _
    left
    rw [show left + 1 - 1 = left by omega]
    change band positive left 1 false left ≠ 0
    rw [band_mark (by omega) (by omega) (Or.inr (by omega))]
    simp) (by simp)
  have htape : t.add (left + 1) (signed positive (-1)) = u := by
    simpa [t, u] using band_fill positive left 0 false (by omega)
  rw [htape, show left + 1 - 2 = left - 1 by omega] at hm
  have hfinish := finish_enter (positive := positive) .leftSelector u (left - 1)
    (band_zero_left (by omega) (Or.inl rfl)) (band_zero_left (by omega) (Or.inl rfl))
  rw [show u.add (left - 1) (signed positive (-1)) = band positive (left - 1) 0 false from
    band_extend positive left (by omega)] at hfinish
  exact hpre.trans (hm.trans hfinish)

/-- With the right selector, the last deferred frame writes two separated
cells. The mark farther left becomes the next entry point. -/
private theorem right_frontier (positive : Bool) (mode : Mode) (left : Int) (spur : Bool)
    (hm : mode ≠ .leftSelector) (hl : left ≤ 0) :
    Steps [body positive mode] ⟨band positive left 0 spur, left, deferred positive mode⟩
      ⟨band positive (if spur then left - 3 else left - 1) 0 (!spur), left - 3,
        body positive mode ++ [.schedMove 1]⟩ := by
  let next := if spur then left - 2 else left - 1
  let t := band positive left 0 spur
  let u := band positive next 0 false
  have hpre : Steps [body positive mode] ⟨t, left, deferred positive mode⟩
      ⟨t, left - 1, afterCall positive mode⟩ := Steps.single rfl
  have hrw : t.add (left - 1) (signed positive (-1)) = u := by
    cases spur
    · exact band_extend positive left hl
    · exact band_join_spur positive left hl
  have hnext : left - 2 ≤ next ∧ next ≤ left - 1 := by cases spur <;> simp [next] <;> omega
  have hmid := middle_skip positive mode t (left - 1) (fun h => (hm h).elim) (by
    intro _
    left
    rw [← Tape.add_self t (left - 1), hrw]
    change band positive next 0 false (left - 1) ≠ 0
    rw [band_mark (by omega) (by omega) (Or.inl (by omega))]
    simp)
  rw [hrw, show left - 1 - 2 = left - 3 by omega] at hmid
  have hfinish := finish_enter (positive := positive) mode u (left - 3)
    (band_zero_left (by omega) (Or.inl rfl)) (band_zero_left (by omega) (Or.inl rfl))
  have htape : u.add (left - 3) (signed positive (-1)) =
      band positive (if spur then left - 3 else left - 1) 0 (!spur) := by
    cases spur with
    | false =>
      change (band positive (left - 1) 0 false).add (left - 3) _ = band positive (left - 1) 0 true
      rw [show left - 3 = left - 1 - 2 by omega, band_add_spur]
    | true =>
      change (band positive (left - 2) 0 false).add (left - 3) _ = band positive (left - 3) 0 false
      rw [show left - 3 = left - 2 - 1 by omega, band_extend positive (left - 2) (by omega)]
  rw [htape] at hfinish
  exact hpre.trans (hmid.trans hfinish)

private theorem bridge (positive : Bool) (mode : Mode) (left : Int)
    (hm : mode ≠ .leftSelector) (hl : left < 0) :
    ∃ tail, Steps [body positive mode] ⟨band positive left 0 true, left - 2, body positive mode⟩
      ⟨band positive left 0 true, left, body positive mode ++ tail⟩ := by
  let t := band positive left 0 true
  let u := t.add (left - 1) (signed positive 1)
  have hk : t (left - 1) = 0 := band_zero_left (by omega) (Or.inr (by omega))
  have hg : t left ≠ 0 := by
    change band positive left 0 true left ≠ 0
    rw [band_mark (by omega) hl (Or.inl (by omega))]
    simp
  have hdest : left - 1 + (1 : Nat) = left := by omega
  have hmove : left - 2 + 1 = left - 1 := by omega
  cases mode with
  | leftSelector => contradiction
  | rightSelector =>
    let b := body positive .rightSelector
    let rest := .move (-1) :: .move (-1) :: finish positive
    have hfirst : step [b] ⟨t, left - 2, b⟩ =
        some ⟨t, left - 1, .add (signed positive 1) :: .dynCall 1 :: afterCall positive .rightSelector⟩ := by
      simp [step, b, body, increment, leadingCall, hmove]
    have hpre : StepN [b] 2 ⟨t, left - 2, b⟩
        ⟨u, left - 1, .dynCall 1 :: afterCall positive .rightSelector⟩ :=
      .tail hfirst (.single rfl)
    have hpos : u (left - 1) ≠ 0 := by simp [u, hk]
    have hskip := skipCall (body := b) (afterCall positive .rightSelector) (n := 1) (Or.inr hpos)
    have hcancel : signed positive 1 + signed positive (-1) = 0 := by cases positive <;> decide
    have hdec : step [b] ⟨u, left - 1, afterCall positive .rightSelector⟩ =
        some ⟨t, left - 1, .dynCall 1 :: rest⟩ := by
      simp [step, afterCall, middle, rest, u, Tape.add_add_self, hcancel, Tape.add_zero_eq]
    have hc := call (body := b) (rest := rest) hk (n := 1) (by rwa [hdest])
    rw [hdest] at hc
    exact ⟨_, 6, ((hpre.trans hskip).trans (StepN.single hdec)).trans (StepN.single hc)⟩
  | earlyRightSelector =>
    let b := body positive .earlyRightSelector
    let rest := .add (signed positive 1) :: .dynCall 1 :: afterCall positive .earlyRightSelector
    have hpre : step [b] ⟨t, left - 2, b⟩ = some ⟨t, left - 1, .dynCall 1 :: rest⟩ := by
      simp [step, b, body, increment, leadingCall, hmove, rest]
    have hc := call (body := b) (rest := rest) hk (n := 1) (by rwa [hdest])
    rw [hdest] at hc
    exact ⟨_, 2, .tail hpre (.single hc)⟩

private theorem split_depth (left : Int) (hl : left ≤ -3) :
    ∃ keep pairs : Nat, keep ≤ 1 ∧ -2 ≤ left + 2 * ((keep + 2 * pairs + 1 : Nat) : Int) ∧
      left + 2 * ((keep + 2 * pairs + 1 : Nat) : Int) < 0 := by
  let length := (-left - 3).toNat
  let count := length / 2
  refine ⟨count % 2, count / 2, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)), ?_, ?_⟩
  · dsimp [count, length]
    omega
  · dsimp [count, length]
    omega

private theorem left_round (positive : Bool) (left : Int) (hl : left ≤ -3) :
    ∃ tail, Steps [body positive .leftSelector]
      ⟨band positive left 0 false, left, body positive .leftSelector⟩
      ⟨band positive (left - 1) 0 false, left - 1, body positive .leftSelector ++ tail⟩ := by
  obtain ⟨keep, pairs, hkeep, hr⟩ := split_depth left hl
  have hs := sweep positive .leftSelector left false keep pairs hr
  have hk : keep = 0 ∨ keep = 1 := by omega
  rcases hk with rfl | rfl
  · let extra := frames positive .leftSelector pairs
    have hf := (left_frontier_zero positive left (by omega)).frame extra
    have hs' : Steps [body positive .leftSelector]
        ⟨band positive left 0 false, left, body positive .leftSelector⟩
        ⟨band positive left 0 false, left, deferred positive .leftSelector ++ extra⟩ := by
      simpa [frames, extra] using hs
    exact ⟨.schedMove 1 :: .move (-1) :: finish positive ++ extra, by
      simpa only [List.append_assoc, List.cons_append] using hs'.trans hf⟩
  · let extra := frames positive .leftSelector (pairs + 1)
    have hf := (left_frontier_one positive left (by omega)).frame extra
    have hs' : Steps [body positive .leftSelector]
        ⟨band positive left 0 false, left, body positive .leftSelector⟩
        ⟨band positive left 1 false, left + 2, deferred positive .leftSelector ++ extra⟩ := by
      simpa only [Int.natCast_one, Int.mul_one, frames, extra] using hs
    exact ⟨.schedMove 1 :: extra, by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs'.trans hf⟩

private theorem right_sweep (positive : Bool) (mode : Mode) (left : Int) (spur : Bool) (pairs : Nat)
    (hm : mode ≠ .leftSelector)
    (hr : -2 ≤ left + 2 * ((2 * pairs + 1 : Nat) : Int) ∧ left + 2 * ((2 * pairs + 1 : Nat) : Int) < 0) :
    ∃ tail, Steps [body positive mode] ⟨band positive left 0 spur, left, body positive mode⟩
      ⟨band positive (if spur then left - 3 else left - 1) 0 (!spur), left - 3,
        body positive mode ++ tail⟩ := by
  have hs := sweep positive mode left spur 0 pairs (by simpa using hr)
  let extra := frames positive mode pairs
  have hs' : Steps [body positive mode] ⟨band positive left 0 spur, left, body positive mode⟩
      ⟨band positive left 0 spur, left, deferred positive mode ++ extra⟩ := by
    simpa [frames, extra] using hs
  have hf := (right_frontier positive mode left spur hm (by omega)).frame extra
  exact ⟨.schedMove 1 :: extra, by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs'.trans hf⟩

private theorem right_round (positive : Bool) (mode : Mode) (pairs : Nat) (hm : mode ≠ .leftSelector) :
    let left := -(4 * (pairs : Int) + 3)
    ∃ tail, Steps [body positive mode] ⟨band positive left 0 false, left, body positive mode⟩
      ⟨band positive (left - 4) 0 false, left - 4, body positive mode ++ tail⟩ := by
  let left := -(4 * (pairs : Int) + 3)
  obtain ⟨tail₁, hr₁⟩ := right_sweep positive mode left false pairs hm (by dsimp [left]; omega)
  simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hr₁
  obtain ⟨tail₂, hb⟩ := bridge positive mode (left - 1) hm (by dsimp [left]; omega)
  obtain ⟨tail₃, hr₂⟩ := right_sweep positive mode (left - 1) true pairs hm (by dsimp [left]; omega)
  have hb' := hb.frame tail₁
  rw [show left - 1 - 2 = left - 3 by omega] at hb'
  have hr₂' := hr₂.frame (tail₂ ++ tail₁)
  rw [show left - 1 - 3 = left - 4 by omega] at hr₂'
  exact ⟨tail₃ ++ (tail₂ ++ tail₁), hr₁.trans (by
    simpa only [List.append_assoc] using hb'.trans (by simpa [List.append_assoc] using hr₂'))⟩

private theorem boot_step (positive : Bool) (mode : Mode) (left : Int) (hl : -2 ≤ left ∧ left ≤ 0) :
    Steps [body positive mode] ⟨band positive left 0 false, left, body positive mode⟩
      ⟨band positive (left - 1) 0 false, left - 1, body positive mode ++ [.schedMove 1]⟩ := by
  have hb := boundary positive mode left left false 0 hl (by omega)
  have hf := finish_enter (positive := positive) mode (band positive left 0 false) (left - 1)
    (band_zero_left (by omega) (Or.inl rfl)) (band_zero_left (by omega) (Or.inl rfl))
  rw [band_extend positive left hl.2] at hf
  exact hb.trans hf

private theorem boot (positive : Bool) (mode : Mode) :
    Steps [body positive mode] ⟨Tape.zero, 0, body positive mode⟩
      ⟨band positive (-3) 0 false, -3, body positive mode ++ [.schedMove 1, .schedMove 1, .schedMove 1]⟩ := by
  have h0 := boot_step positive mode 0 (by decide)
  have h1 := (boot_step positive mode (-1) (by decide)).frame [.schedMove 1]
  have h2 := (boot_step positive mode (-2) (by decide)).frame [.schedMove 1, .schedMove 1]
  have hz : band positive 0 0 false = Tape.zero := by
    funext a
    simp [band_full, Tape.zero, show ¬(0 ≤ a ∧ a < 0) by omega]
  rw [hz] at h0
  rw [List.append_assoc] at h1 h2
  exact h0.trans (h1.trans h2)

private theorem noHalt_of_round (positive : Bool) (mode : Mode) (P : Int → Prop)
    (hinit : P (-3)) (advance : ∀ left, P left →
      ∃ next tail, next < left ∧ P next ∧
        Steps [body positive mode] ⟨band positive left 0 false, left, body positive mode⟩
          ⟨band positive next 0 false, next, body positive mode ++ tail⟩) :
    NoHalt [body positive mode] ⟨Tape.zero, 0, body positive mode⟩ := by
  let b := body positive mode
  let I (c : Config) : Prop := ∃ h tail, P h ∧ c = ⟨band positive h 0 false, h, b ++ tail⟩
  obtain ⟨n, hb⟩ := boot positive mode
  have hnext : NoHalt [b] ⟨band positive (-3) 0 false, -3, b ++ [.schedMove 1, .schedMove 1, .schedMove 1]⟩ := by
    refine @SmallUpper.noHalt_of_invariant [b] I ?_ _ ⟨-3, _, hinit, rfl⟩
    rintro c ⟨left, tail, hp, rfl⟩
    obtain ⟨next, extra, hlt, hprop, k, hrun⟩ := advance left hp
    have hk : k ≠ 0 := by
      intro hz
      subst k
      have he := congrArg Config.head (StepN.deterministic (.refl _) hrun)
      change left = next at he
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact ⟨m, _, by simpa only [List.append_assoc] using hrun.frame tail,
      ⟨next, extra ++ tail, hprop, rfl⟩⟩
  intro n c hc
  exact UpperCounter.noHalt_after hb hnext hc

/-- Each complete sweep grows the occupied band by one cell to the left. -/
theorem noHalt_left (positive : Bool) :
    NoHalt [body positive .leftSelector] ⟨Tape.zero, 0, body positive .leftSelector⟩ :=
  noHalt_of_round positive .leftSelector (· ≤ -3) (by decide) fun left hl => by
    obtain ⟨tail, hr⟩ := left_round positive left hl
    exact ⟨left - 1, tail, by omega, by omega, hr⟩

/-- Two complete sweeps connect the isolated mark to the band and extend it
by four cells to the left. -/
theorem noHalt_right (positive : Bool) (mode : Mode) (hm : mode ≠ .leftSelector) :
    NoHalt [body positive mode] ⟨Tape.zero, 0, body positive mode⟩ :=
  noHalt_of_round positive mode (fun left => ∃ k : Nat, left = -(4 * (k : Int) + 3)) ⟨0, by decide⟩
    fun left ⟨pairs, hleft⟩ => by
      subst left
      obtain ⟨tail, hr⟩ := right_round positive mode pairs hm
      exact ⟨_, tail, by omega, ⟨pairs + 1, by omega⟩, hr⟩

end Promo.UpperCounterUnwind
