import Promo.Shortcuts

/-!
# Two-cell recursion in iPromo

Procedure 1, `->#<#++<+@->`, recurses on the cell to its right and then on
its own decremented cell. It adds two to its head, increments the
selector to its left and makes a final dynamic call back to its head.
A positive selector makes this final call skip. A zero selector enables
the call under the positive selector rule, adding an exponential to
the response in the right cell.
-/

namespace Promo.Hyper

open Steps

/-- The transformation of the head when the left selector is zero. -/
def g (x : Nat) : Nat := 2 * iterAffine 2 x

theorem g_zero : g 0 = 0 := rfl

theorem g_succ (k : Nat) : g (k + 1) = 2 * (g k + 2) := by
  rw [g, g, iterAffine]
  omega

theorem g_eq_pow (k : Nat) : g k = 4 * (2 ^ k - 1) := by
  unfold g
  rw [iterAffine_two_eq, Nat.pow_succ]
  have hp : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
  omega

/-- The transformation of the right cell when the left selector is zero.
    The initial value of the call's head cell is the first argument. -/
def response : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => g (2 ^ (g k + 1) * response k (if k = 0 then g y else 2 * y))

private def procedure : Body :=
  [.add (-1), .move 1, .staticCall 1, .move (-1), .staticCall 1, .add 1, .add 1,
    .move (-1), .add 1, .dynCall 1, .add (-1), .move 1]

/-- Overwrite the head and its immediate right neighbor. -/
private def writePair (t : Tape) (h : Int) (x y : Nat) : Tape :=
  (t.set h x).set (h + 1) y

@[simp] private theorem writePair_head (t : Tape) (h : Int) (x y : Nat) :
    writePair t h x y h = (x : Int) := by
  simp [writePair, show h ≠ h + 1 by omega]

@[simp] private theorem writePair_right (t : Tape) (h : Int) (x y : Nat) :
    writePair t h x y (h + 1) = (y : Int) := by
  simp [writePair]

private theorem writePair_other (t : Tape) {h i : Int} (x y : Nat)
    (hi : i ≠ h) (hr : i ≠ h + 1) : writePair t h x y i = t i := by
  simp [writePair, hi, hr]

@[simp] private theorem writePair_left (t : Tape) (h : Int) (x y : Nat) :
    writePair t h x y (h - 1) = t (h - 1) :=
  writePair_other t x y (by omega) (by omega)

@[simp] private theorem writePair_beyond (t : Tape) (h : Int) (x y : Nat) :
    writePair t h x y (h + 2) = t (h + 2) :=
  writePair_other t x y (by omega) (by omega)

private theorem writePair_eq_self {t : Tape} {h : Int} {x y : Nat}
    (hx : t h = (x : Int)) (hy : t (h + 1) = (y : Int)) :
    writePair t h x y = t := by
  funext i
  by_cases hi : i = h
  · subst i
    simp [hx]
  by_cases hr : i = h + 1
  · subst i
    simp [hy]
  exact writePair_other t x y hi hr

@[simp] private theorem writePair_writePair (t : Tape) (h : Int) (a b x y : Nat) :
    writePair (writePair t h a b) h x y = writePair t h x y := by
  funext i
  by_cases hi : i = h
  · subst i
    simp
  by_cases hr : i = h + 1
  · subst i
    simp
  rw [writePair_other _ x y hi hr, writePair_other _ a b hi hr,
    writePair_other _ x y hi hr]

private theorem writePair_zero {t : Tape} {h : Int} (x : Nat) (hz : t (h + 1) = 0) :
    writePair t h x 0 = t.set h x := by
  unfold writePair
  have hr : (t.set h x) (h + 1) = 0 := by
    rw [Tape.set_other _ (by omega), hz]
  simpa only [hr, Int.natCast_zero] using Tape.set_eq_self (t.set h x) (h + 1)

private theorem writePair_add_left (t : Tape) (h : Int) (x y : Nat) (d : Int) :
    writePair (t.add (h - 1) d) h x y = (writePair t h x y).add (h - 1) d := by
  funext i
  by_cases hi : i = h
  · subst i
    simp [show h ≠ h - 1 by omega]
  by_cases hr : i = h + 1
  · subst i
    simp [show h + 1 ≠ h - 1 by omega]
  rw [writePair_other _ x y hi hr]
  by_cases hl : i = h - 1
  · subst i
    simp
  rw [Tape.add_other _ hl, Tape.add_other _ hl, writePair_other _ x y hi hr]

private theorem add_head_writePair (t : Tape) (h : Int) (x y d : Nat) :
    (writePair t h x y).add h d = writePair t h (x + d) y := by
  funext i
  by_cases hi : i = h
  · subst i
    simp
  by_cases hr : i = h + 1
  · subst i
    simp [show h + 1 ≠ h by omega]
  rw [Tape.add_other _ hi, writePair_other _ x y hi hr, writePair_other _ (x + d) y hi hr]

private theorem dyn_skip {main : Body} {t : Tape} {h : Int} {l : Nat}
    (hl : t (h - 1) = ((l + 2 : Nat) : Int)) :
    Steps [main, procedure] ⟨t, h - 1, [.dynCall 1]⟩ ⟨t, h - 1, []⟩ := by
  have ht := Steps.dynCall_skip_absent (procs := [main, procedure]) t
    (h - 1) 1 (l + 2) [] hl (by rfl)
  rw [show h - 1 + (1 : Nat) = h by omega] at ht
  exact ht.trans (schedMove_step t h 1 [])

private theorem dyn_one {main : Body} {t u : Tape} {h : Int}
    (hl : t (h - 1) = 1)
    (hc : Steps [main, procedure] ⟨t, h, [.staticCall 1]⟩ ⟨u, h, []⟩) :
    Steps [main, procedure] ⟨t, h - 1, [.dynCall 1]⟩ ⟨u, h - 1, []⟩ := by
  have hs : step [main, procedure] ⟨t, h - 1, [.dynCall 1]⟩ =
      step [main, procedure] ⟨t, h, [.staticCall 1, .schedMove 1]⟩ := by
    simp [step, hl]
  obtain ⟨_, hc⟩ := hc.frame_nil [.schedMove 1]
  cases hc with
  | tail hstep hrest =>
    exact (Steps.trans ⟨_, .tail (hs.trans hstep) hrest⟩ (schedMove_step u h 1 []))

/-- Execute the nonrecursive instructions of the procedure around its three calls. -/
private theorem run_succ {main : Body} {t : Tape} {h : Int} {k y a b c d : Nat}
    (hx : t h = ((k + 1 : Nat) : Int))
    (hright : Steps [main, procedure] ⟨t.add h (-1), h + 1, [.staticCall 1]⟩
      ⟨writePair t h k y, h + 1, []⟩)
    (hself : Steps [main, procedure] ⟨writePair t h k y, h, [.staticCall 1]⟩
      ⟨writePair t h a b, h, []⟩)
    (hdyn : Steps [main, procedure]
      ⟨(writePair t h (a + 2) b).add (h - 1) 1, h - 1, [.dynCall 1]⟩
      ⟨(writePair t h c d).add (h - 1) 1, h - 1, []⟩) :
    Steps [main, procedure] ⟨t, h, [.staticCall 1]⟩
      ⟨writePair t h c d, h, []⟩ := by
  apply Steps.trans (staticCall_enter t h 1 procedure [] (by omega) rfl)
  simp only [procedure, List.append_nil]
  apply Steps.trans (add_step t h (-1) _)
  apply Steps.trans (move_step (t.add h (-1)) h 1 _)
  apply Steps.trans (hright.frame_nil _)
  apply Steps.trans (move_step (writePair t h k y) (h + 1) (-1) _)
  rw [show h + 1 + (-1) = h by omega]
  apply Steps.trans (hself.frame_nil _)
  have hs := add_ones [main, procedure] 2 (writePair t h a b) h
    [.move (-1), .add 1, .dynCall 1, .add (-1), .move 1]
  rw [add_head_writePair] at hs
  apply Steps.trans hs
  apply Steps.trans (move_step (writePair t h (a + 2) b) h (-1) _)
  rw [show h + (-1) = h - 1 by omega]
  apply Steps.trans (add_step (writePair t h (a + 2) b) (h - 1) 1 _)
  apply Steps.trans (hdyn.frame_nil _)
  apply Steps.trans (add_step ((writePair t h c d).add (h - 1) 1) (h - 1) (-1) _)
  rw [Tape.add_add_self, show (1 : Int) + (-1) = 0 by decide, Tape.add_zero_eq]
  simpa only [Int.sub_add_cancel] using move_step (writePair t h c d) (h - 1) 1 []

private theorem dec_eq {t : Tape} {h : Int} {k : Nat}
    (hx : t h = ((k + 1 : Nat) : Int)) : t.add h (-1) = t.set h (k : Int) := by
  rw [Tape.add_eq_set]
  congr 1
  omega

private theorem run_one_succ {main : Body} {t : Tape} {h : Int} {k a c : Nat}
    (hx : t h = ((k + 1 : Nat) : Int)) (hz : t (h + 1) = 0)
    (hself : Steps [main, procedure] ⟨t.set h k, h, [.staticCall 1]⟩ ⟨t.set h a, h, []⟩)
    (hdyn : Steps [main, procedure] ⟨(t.set h (a + 2 : Nat)).add (h - 1) 1, h - 1, [.dynCall 1]⟩
      ⟨(t.set h c).add (h - 1) 1, h - 1, []⟩) :
    Steps [main, procedure] ⟨t, h, [.staticCall 1]⟩ ⟨t.set h c, h, []⟩ := by
  have hright := staticCall_skip_zero (procs := [main, procedure]) (t.add h (-1)) (h + 1) 1 []
    (by simpa [show h + 1 ≠ h by omega] using hz)
  have he := run_succ (main := main) (t := t) (h := h) (k := k) (y := 0) (a := a) (b := 0)
    (c := c) (d := 0) hx
  simp only [writePair_zero _ hz] at he
  exact he (by simpa only [dec_eq hx] using hright) hself hdyn

private theorem set_add_other (t : Tape) {a b : Int} (hne : a ≠ b) (x d : Int) :
    (t.add a d).set b x = (t.set b x).add a d := by
  funext i
  by_cases hi : i = b
  · subst i
    simp [hne.symm]
  by_cases ha : i = a
  · subst i
    simp [hne]
  simp [hi, ha]

/-- With a blank right cell and a positive selector, procedure 1 doubles the head. -/
private theorem run_one_pos {main : Body} {t : Tape} {h : Int} (l x : Nat)
    (hx : t h = (x : Int)) (hl : t (h - 1) = ((l + 1 : Nat) : Int))
    (hz : t (h + 1) = 0) :
    Steps [main, procedure] ⟨t, h, [.staticCall 1]⟩ ⟨t.set h (2 * x : Nat), h, []⟩ := by
  induction x generalizing t with
  | zero =>
    have hp : t h = 0 := by simpa using hx
    have he : t.set h (2 * 0 : Nat) = t := by
      simpa only [hp, Nat.mul_zero, Int.natCast_zero] using Tape.set_eq_self t h
    rw [he]
    exact staticCall_skip_zero t h 1 [] hp
  | succ k ih =>
    have hne : h - 1 ≠ h := by omega
    have hright : h + 1 ≠ h := by omega
    have hself := ih (t := t.set h (k : Int)) (by simp) (by simpa [hne]) (by simpa [hright])
    rw [Tape.set_set_self] at hself
    have hraised : ((t.set h (2 * k + 2 : Nat)).add (h - 1) 1) (h - 1) =
        ((l + 2 : Nat) : Int) := by
      simp [hne, hl, Int.add_assoc]
    have hdyn := dyn_skip (main := main) hraised
    rw [Nat.mul_succ]
    exact run_one_succ hx hz hself hdyn

/-- With a blank right cell and a zero selector, procedure 1 applies `g`. -/
private theorem run_one_zero {main : Body} {t : Tape} {h : Int} (x : Nat)
    (hx : t h = (x : Int)) (hl : t (h - 1) = 0) (hz : t (h + 1) = 0) :
    Steps [main, procedure] ⟨t, h, [.staticCall 1]⟩
      ⟨t.set h (g x), h, []⟩ := by
  induction x generalizing t with
  | zero =>
    have hp : t h = 0 := by simpa using hx
    have he : t.set h (g 0) = t := by
      simpa only [hp, g_zero, Int.natCast_zero] using Tape.set_eq_self t h
    rw [he]
    exact staticCall_skip_zero t h 1 [] hp
  | succ k ih =>
    have hne : h - 1 ≠ h := by omega
    have hright : h + 1 ≠ h := by omega
    have hself := ih (t := t.set h (k : Int)) (by simp) (by simpa [hne]) (by simpa [hright])
    rw [Tape.set_set_self] at hself
    let u := (t.set h (g k + 2 : Nat)).add (h - 1) 1
    have hraised : u (h - 1) = 1 := by simp [u, hne, hl]
    have hhead : u h = ((g k + 2 : Nat) : Int) := by simp [u, hne.symm]
    have hblank : u (h + 1) = 0 := by simp [u, show h + 1 ≠ h - 1 by omega, hright, hz]
    have hpos := run_one_pos (main := main) 0 _ hhead hraised hblank
    dsimp only [u] at hpos hraised
    rw [set_add_other _ hne, Tape.set_set_self] at hpos
    have hdyn := dyn_one hraised hpos
    rw [g_succ]
    exact run_one_succ hx hz hself hdyn

private def rightAfter (k y : Nat) : Nat := if k = 0 then g y else 2 * y

/-- The first recursive call is on the right, with the decremented head as selector. -/
private theorem run_right {main : Body} {t : Tape} {h : Int} {k y : Nat}
    (hx : t h = ((k + 1 : Nat) : Int)) (hy : t (h + 1) = (y : Int))
    (hz : t (h + 2) = 0) :
    Steps [main, procedure] ⟨t.add h (-1), h + 1, [.staticCall 1]⟩
      ⟨writePair t h k (rightAfter k y), h + 1, []⟩ := by
  rw [dec_eq hx]
  change Steps [main, procedure] ⟨t.set h k, h + 1, [.staticCall 1]⟩
    ⟨(t.set h k).set (h + 1) (rightAfter k y), h + 1, []⟩
  have hr : (t.set h k) (h + 1) = (y : Int) := by simp [show h + 1 ≠ h by omega, hy]
  have hl : (t.set h k) (h + 1 - 1) = (k : Int) := by simp
  have hb : (t.set h k) (h + 1 + 1) = 0 := by
    rw [show h + 1 + 1 = h + 2 by omega, Tape.set_other _ (by omega), hz]
  cases k with
  | zero => exact run_one_zero y hr hl hb
  | succ k => exact run_one_pos k y hr hl hb

private def positiveResponse : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => g (2 ^ k * y)

private theorem positiveResponse_step (k y : Nat) :
    positiveResponse k (rightAfter k y) = positiveResponse (k + 1) y := by
  cases k with
  | zero => simp [positiveResponse, rightAfter]
  | succ k => simp [positiveResponse, rightAfter, Nat.pow_succ, Nat.mul_assoc]

/-- A positive left selector makes the final dynamic call skip. -/
private theorem run_pair_pos {main : Body} {t : Tape} {h : Int} (l x y : Nat)
    (hx : t h = (x : Int)) (hy : t (h + 1) = (y : Int))
    (hl : t (h - 1) = ((l + 1 : Nat) : Int)) (hz : t (h + 2) = 0) :
    Steps [main, procedure] ⟨t, h, [.staticCall 1]⟩
      ⟨writePair t h (2 * x) (positiveResponse x y), h, []⟩ := by
  induction x generalizing t y with
  | zero =>
    rw [Nat.mul_zero, positiveResponse, writePair_eq_self hx hy]
    exact staticCall_skip_zero t h 1 [] (by simpa using hx)
  | succ k ih =>
    have hright := run_right (main := main) hx hy hz
    have hself := ih (t := writePair t h k (rightAfter k y)) (y := rightAfter k y)
      (by simp) (by simp) (by simpa) (by simpa)
    rw [writePair_writePair] at hself
    have hraised : ((writePair t h (2 * k + 2) (positiveResponse k (rightAfter k y))).add
        (h - 1) 1) (h - 1) = ((l + 2 : Nat) : Int) := by
      simp [hl, Int.add_assoc]
    have hdyn := dyn_skip (main := main) hraised
    rw [Nat.mul_succ, ← positiveResponse_step]
    exact run_succ hx hright hself hdyn

/-- A zero left selector enables the final dynamic call, under a positive selector. -/
private theorem run_pair_zero {main : Body} {t : Tape} {h : Int} (x y : Nat)
    (hx : t h = (x : Int)) (hy : t (h + 1) = (y : Int))
    (hl : t (h - 1) = 0) (hz : t (h + 2) = 0) :
    Steps [main, procedure] ⟨t, h, [.staticCall 1]⟩
      ⟨writePair t h (g x) (response x y), h, []⟩ := by
  induction x generalizing t y with
  | zero =>
    rw [g_zero, response, writePair_eq_self hx hy]
    exact staticCall_skip_zero t h 1 [] (by simpa using hx)
  | succ k ih =>
    have hright := run_right (main := main) hx hy hz
    have hself := ih (t := writePair t h k (rightAfter k y)) (y := rightAfter k y)
      (by simp) (by simp) (by simpa) (by simpa)
    rw [writePair_writePair] at hself
    let u := (writePair t h (g k + 2) (response k (rightAfter k y))).add (h - 1) 1
    have hraised : u (h - 1) = 1 := by simp [u, hl]
    have hhead : u h = ((g k + 2 : Nat) : Int) := by simp [u, show h ≠ h - 1 by omega]
    have hrightCell : u (h + 1) = (response k (rightAfter k y) : Int) := by
      simp [u, show h + 1 ≠ h - 1 by omega]
    have hblank : u (h + 2) = 0 := by simp [u, show h + 2 ≠ h - 1 by omega, hz]
    have hpos := run_pair_pos (main := main) 0 _ _ hhead hrightCell hraised hblank
    dsimp only [u] at hpos hraised
    rw [writePair_add_left, writePair_writePair] at hpos
    have hdyn := dyn_one hraised hpos
    rw [g_succ]
    exact run_succ hx hright hself hdyn

private def start : Body := [.move 1, .add 1, .move (-1), .dynCall 1]

private def seed : Tape := writePair Tape.zero 1 1 2

/-- The first `@` reenters main at cell 1. The second `@` selects procedure 1
    and doubles cell 2 under the positive selector at cell 1. -/
private theorem setup (s : Body) :
    Steps [start ++ s, procedure] ⟨Tape.zero, 0, start ++ s⟩
      ⟨seed, 1, s ++ .schedMove 1 :: s⟩ := by
  let a := Tape.zero.set 1 1
  let b := a.set 2 1
  have hc := run_one_pos (main := start ++ s) (t := b) (h := 2) 0 1
    (by decide) (by decide) (by decide)
  have hd := dyn_one (show b (2 - 1) = 1 by decide) hc
  have hseed : b.set 2 (2 : Nat) = seed := by
    simp [b, a, seed, writePair, Tape.set_set_self]
  rw [hseed] at hd
  simp only [start, List.cons_append, List.nil_append]
  apply Steps.trans (move_step Tape.zero 0 1 _)
  apply Steps.trans (add_step Tape.zero 1 1 _)
  apply Steps.trans (move_step a 1 (-1) _)
  apply Steps.trans (dynCall_enter a 0 1 0 (start ++ s) s (by decide) (by decide) rfl)
  simp only [start, List.cons_append, List.nil_append]
  apply Steps.trans (move_step a 1 1 _)
  apply Steps.trans (add_step a 2 1 _)
  rw [show a.add 2 1 = b by rw [Tape.add_eq_set]; rfl]
  apply Steps.trans (move_step b 2 (-1) _)
  exact hd.frame_nil _

private def start21 : Body := [.move 1, .add 1, .staticCall 1, .move (-1), .dynCall 1]

private def seed21 : Tape := writePair Tape.zero 1 4 2

/-- The first static call raises cell 1 to 4. In the reentered main this gives
    a positive selector for cell 2 and skips the inner dynamic call. -/
private theorem setup21 (s : Body) :
    Steps [start21 ++ s, procedure] ⟨Tape.zero, 0, start21 ++ s⟩
      ⟨seed21, 1, s ++ .schedMove 1 :: s⟩ := by
  let a := Tape.zero.set 1 1
  let b := Tape.zero.set 1 4
  let c := b.set 2 1
  have ha := run_one_zero (main := start21 ++ s) (t := a) (h := 1) 1
    (by decide) (by decide) (by decide)
  have hb : a.set 1 (g 1) = b := by simp [a, b, show g 1 = 4 from rfl, Tape.set_set_self]
  rw [hb] at ha
  have hc := run_one_pos (main := start21 ++ s) (t := c) (h := 2) 3 1
    (by decide) (by decide) (by decide)
  have hd : c.set 2 (2 * 1 : Nat) = seed21 := by
    simp [c, b, seed21, writePair, Tape.set_set_self]
  rw [hd] at hc
  have hskip := dyn_skip (main := start21 ++ s) (t := seed21) (h := 2) (l := 2)
    (by decide)
  simp only [start21, List.cons_append, List.nil_append]
  apply Steps.trans (move_step Tape.zero 0 1 _)
  apply Steps.trans (add_step Tape.zero 1 1 _)
  apply Steps.trans (ha.frame_nil _)
  apply Steps.trans (move_step b 1 (-1) _)
  apply Steps.trans (dynCall_enter b 0 1 0 (start21 ++ s) s (by decide) (by decide) rfl)
  simp only [start21, List.cons_append, List.nil_append]
  apply Steps.trans (move_step b 1 1 _)
  apply Steps.trans (add_step b 2 1 _)
  rw [show b.add 2 1 = c by rw [Tape.add_eq_set]; rfl]
  apply Steps.trans (hc.frame_nil _)
  apply Steps.trans (move_step seed21 2 (-1) _)
  exact hskip.frame_nil _

private def suffix : Body := [.staticCall 1, .move 1]

private def suffix22 : Body := .staticCall 1 :: .add 1 :: suffix

private theorem run_suffix {main : Body} {t : Tape} {h : Int} (x y : Nat)
    (hx : t h = (x : Int)) (hy : t (h + 1) = (y : Int))
    (hl : t (h - 1) = 0) (hz : t (h + 2) = 0) :
    Steps [main, procedure] ⟨t, h, suffix⟩
      ⟨writePair t h (g x) (response x y), h + 1, []⟩ := by
  have hc := run_pair_zero (main := main) x y hx hy hl hz
  exact (hc.frame_nil [.move 1]).trans (move_step _ h 1 [])

private theorem run_suffix22 {main : Body} {t : Tape} {h : Int} (x y : Nat)
    (hx : t h = (x : Int)) (hy : t (h + 1) = (y : Int))
    (hl : t (h - 1) = 0) (hz : t (h + 2) = 0) :
    Steps [main, procedure] ⟨t, h, suffix22⟩
      ⟨writePair t h (g (g x + 1)) (response (g x + 1) (response x y)), h + 1, []⟩ := by
  have ha := run_pair_zero (main := main) x y hx hy hl hz
  have hb := run_suffix (main := main) (t := writePair t h (g x + 1) (response x y)) (h := h)
    (g x + 1) (response x y) (by simp) (by simp) (by simpa) (by simpa)
  rw [writePair_writePair] at hb
  have hinc := add_step (procs := [main, procedure]) (writePair t h (g x) (response x y)) h 1 suffix
  rw [← Int.natCast_one, add_head_writePair] at hinc
  exact (ha.frame_nil (.add 1 :: suffix)).trans (hinc.trans hb)

private theorem run_twice {main s : Body} {initial : Tape} {x y : Nat}
    (headOut : Nat → Nat) (rightOut : Nat → Nat → Nat)
    (hsetup : Steps [main, procedure] ⟨Tape.zero, 0, main⟩
      ⟨initial, 1, s ++ .schedMove 1 :: s⟩)
    (hx : initial 1 = (x : Int)) (hy : initial 2 = (y : Int))
    (hl : initial 0 = 0) (hz : initial 3 = 0)
    (hs : ∀ {t : Tape} {h : Int} (x y : Nat),
      t h = (x : Int) → t (h + 1) = (y : Int) → t (h - 1) = 0 → t (h + 2) = 0 →
      Steps [main, procedure] ⟨t, h, s⟩
        ⟨writePair t h (headOut x) (rightOut x y), h + 1, []⟩) :
    ∃ t, Steps [main, procedure] ⟨Tape.zero, 0, main⟩ ⟨t, 2, []⟩ ∧
      t 2 = (rightOut (headOut x) (rightOut x y) : Int) := by
  let u := writePair initial 1 (headOut x) (rightOut x y)
  have ha := hs (t := initial) (h := 1) x y hx hy hl hz
  have hb := hs (t := u) (h := 1) (headOut x) (rightOut x y)
    (writePair_head _ _ _ _) (writePair_right _ _ _ _)
    ((writePair_left _ _ _ _).trans hl) ((writePair_beyond _ _ _ _).trans hz)
  refine ⟨writePair u 1 (headOut (headOut x)) (rightOut (headOut x) (rightOut x y)),
    ?_, writePair_right _ _ _ _⟩
  apply Steps.trans hsetup
  apply Steps.trans (ha.frame_nil (.schedMove 1 :: s))
  apply Steps.trans (schedMove_step u 2 1 s)
  exact hb

/-- Source of the length-20 witness. -/
def source20 : String := ">+<@#>+-->#<#++<+@->"

/-- Source of the length-21 witness. -/
def source21 : String := ">+#<@#>+-->#<#++<+@->"

/-- Source of the length-22 witness. -/
def source22 : String := ">+<@#+#>+-->#<#++<+@->"

/-- The exact output of the length-20 witness. -/
noncomputable def output20 : Nat := response 4 (response 1 2)

/-- The exact output of the length-21 witness. -/
noncomputable def output21 : Nat := response 60 (response 4 2)

/-- The exact output of the length-22 witness. -/
noncomputable def output22 : Nat := response (2 ^ 126 - 3) (response 124 (response 5 (response 1 2)))

private theorem decode20 : decode source20 = ⟨false, [start ++ suffix, procedure]⟩ := rfl

private theorem decode21 : decode source21 = ⟨false, [start21 ++ suffix, procedure]⟩ := rfl

private theorem decode22 : decode source22 = ⟨false, [start ++ suffix22, procedure]⟩ := rfl

theorem exact_20_hyper : ExactWitness 20 (output20 : Int) := by
  refine ⟨source20, rfl, rfl, ?_⟩
  unfold HaltsWith
  rw [decode20]
  have hr := run_twice (x := 1) (y := 2) g response (setup suffix) rfl rfl rfl rfl run_suffix
  rw [show g 1 = 4 from rfl] at hr
  obtain ⟨t, ht, ho⟩ := hr
  exact ⟨⟨t, 2, []⟩, ht, rfl, ho⟩

theorem exact_21_hyper : ExactWitness 21 (output21 : Int) := by
  refine ⟨source21, rfl, rfl, ?_⟩
  unfold HaltsWith
  rw [decode21]
  have hr := run_twice (x := 4) (y := 2) g response (setup21 suffix) rfl rfl rfl rfl run_suffix
  rw [show g 4 = 60 from rfl] at hr
  obtain ⟨t, ht, ho⟩ := hr
  exact ⟨⟨t, 2, []⟩, ht, rfl, ho⟩

theorem exact_22_hyper : ExactWitness 22 (output22 : Int) := by
  refine ⟨source22, rfl, rfl, ?_⟩
  unfold HaltsWith
  rw [decode22]
  have hr := run_twice (x := 1) (y := 2) (fun x => g (g x + 1))
    (fun x y => response (g x + 1) (response x y)) (setup suffix22) rfl rfl rfl rfl run_suffix22
  have hlarge : g 124 + 1 = 2 ^ 126 - 3 := by
    have hp : (2 : Nat) ^ 126 = 2 ^ 124 * 2 ^ 2 := Nat.pow_add 2 124 2
    rw [g_eq_pow, hp]
  rw [show g 1 + 1 = 5 from rfl, show g 5 = 124 from rfl, hlarge] at hr
  obtain ⟨t, ht, ho⟩ := hr
  exact ⟨⟨t, 2, []⟩, ht, rfl, ho⟩

end Promo.Hyper
