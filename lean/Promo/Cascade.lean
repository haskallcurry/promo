import Promo.Shortcuts

/-!
# Multiplication down a row of cells

Procedure 1 is `-#<#>` followed by `m` pluses. A call on `x` first counts down to zero.
Each of the `x` returns calls procedure 1 one cell to the left, moves back and adds `m`.
Consequently the head cell is multiplied by `m` and its left neighbour by `m^x`.
The same rule applies recursively along the row, stopping at a zero.

We count the calls symbolically. The proof of termination is by induction first on
the width of the row and then on the value in its rightmost cell.
-/

namespace Promo.Cascade

open Steps

/-- The sum of the first `n` powers of `m`, starting at 1. -/
def geom (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geom m n + m ^ n

theorem geom_add (m a b : Nat) :
    geom m (a + b) = geom m a + m ^ a * geom m b := by
  induction b with
  | zero => simp [geom]
  | succ b ih =>
    rw [← Nat.add_assoc, geom, ih, geom, Nat.mul_add, Nat.pow_add, Nat.add_assoc]

theorem geom_closed {m : Nat} (hm : 1 < m) (n : Nat) :
    geom m n = (m ^ n - 1) / (m - 1) := by
  have eq : geom m n * (m - 1) + 1 = m ^ n := by
    induction n with
    | zero => simp [geom]
    | succ n ih =>
      rw [geom, Nat.add_mul, Nat.pow_succ]
      have h : m ^ n * (m - 1) + m ^ n = m ^ n * m := by
        rw [← Nat.mul_succ, show (m - 1).succ = m by omega]
      omega
  exact (Nat.div_eq_of_eq_mul_left (by omega) (by omega)).symm

theorem geom_two (n : Nat) : geom 2 n = 2 ^ n - 1 := by
  rw [geom_closed (by decide), Nat.div_one]

theorem geom_mono {m m' a b : Nat} (hm : m ≤ m') (hn : a ≤ b) :
    geom m a ≤ geom m' b := by
  have base : geom m a ≤ geom m' a := by
    clear hn
    induction a with
    | zero => exact Nat.le_refl _
    | succ a ih => exact Nat.add_le_add ih (Nat.pow_le_pow_left hm a)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [geom_add]
  exact Nat.le_trans base (Nat.le_add_right _ _)

/-- After `r` calls, a cell initially holding `x` has caused `x * geom m r`
    calls on the next cell. Lists run from the head towards the left. -/
def cascade (m r : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => x * m ^ r :: cascade m (x * geom m r) xs

@[simp] theorem cascade_length (m r : Nat) (xs : List Nat) :
    (cascade m r xs).length = xs.length := by
  induction xs generalizing r <;> simp [cascade, *]

@[simp] theorem cascade_zero (m : Nat) (xs : List Nat) : cascade m 0 xs = xs := by
  induction xs <;> simp [cascade, geom, *]

theorem cascade_one (m x : Nat) (xs : List Nat) :
    cascade m 1 (x :: xs) = x * m :: cascade m x xs := by
  simp [cascade, geom]

theorem cascade_add (m a b : Nat) (xs : List Nat) :
    cascade m b (cascade m a xs) = cascade m (a + b) xs := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [cascade, ih, geom_add, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]

/-- The specified cells, with zeros everywhere to their left.
    Cells to the right of the head are unrestricted. -/
def Cells (t : Tape) (h : Int) : List Nat → Prop
  | [] => ∀ j ≤ h, t j = 0
  | x :: xs => t h = (x : Int) ∧ Cells t (h - 1) xs

theorem Cells.add_right {t : Tape} {h i : Int} {xs : List Nat} (a : Cells t h xs)
    (hi : h < i) (d : Int) : Cells (t.add i d) h xs := by
  induction xs generalizing h with
  | nil =>
    intro j hj
    rw [Tape.add_other t (by omega), a j hj]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := a
    exact ⟨by rw [Tape.add_other t (by omega), hx], ih hxs (by omega)⟩

def body (m : Nat) : Body :=
  [.add (-1), .staticCall 1, .move (-1), .staticCall 1, .move 1] ++
    List.replicate m (.add 1)

/-- One guarded call, with an arbitrary continuation. No cell to the right changes. -/
theorem run {procs : List Body} {m : Nat} (hp : getProc? procs 1 = some (body m))
    {t : Tape} {h : Int} {xs : List Nat} (a : Cells t h xs) (rest : Body) :
    ∃ t', Steps procs ⟨t, h, .staticCall 1 :: rest⟩ ⟨t', h, rest⟩ ∧
      Cells t' h (cascade m 1 xs) ∧ ∀ j > h, t' j = t j := by
  induction xs using (measure (@List.length Nat)).wf.induction generalizing t h rest with
  | h xs shorter =>
    cases xs with
    | nil =>
      exact ⟨t, staticCall_skip_zero t h 1 rest (a h (by omega)), a, fun _ _ => rfl⟩
    | cons x xs =>
      rw [cascade_one]
      induction x generalizing t rest with
      | zero =>
        obtain ⟨hx, hxs⟩ := a
        rw [Nat.zero_mul, cascade_zero]
        exact ⟨t, staticCall_skip_zero t h 1 rest hx, ⟨hx, hxs⟩, fun _ _ => rfl⟩
      | succ k ih =>
        obtain ⟨hx, hxs⟩ := a
        have dec : Cells (t.add h (-1)) h (k :: xs) :=
          ⟨by rw [Tape.add_self]; omega, hxs.add_right (by omega) _⟩
        let post := List.replicate m (Instr.add 1) ++ rest
        obtain ⟨u, hu, ⟨uk, us⟩, ur⟩ :=
          ih (.move (-1) :: .staticCall 1 :: .move 1 :: post) shorter dec
        have width : (cascade m k xs).length < ((k + 1) :: xs).length := by simp
        obtain ⟨v, hv, vs, vr⟩ := shorter (cascade m k xs) width us (.move 1 :: post)
        refine ⟨v.add h m, ?_, ?_, ?_⟩
        · apply Steps.trans (staticCall_enter t h 1 _ rest (by omega) hp)
          simp only [body, List.cons_append, List.nil_append]
          apply Steps.trans (add_step t h (-1) _)
          apply Steps.trans hu
          apply Steps.trans (move_step u h (-1) _)
          rw [show h + (-1) = h - 1 by omega]
          apply Steps.trans hv
          apply Steps.trans (move_step v (h - 1) 1 post)
          rw [Int.sub_add_cancel]
          exact add_ones procs m v h rest
        · rw [cascade_add] at vs
          refine ⟨?_, vs.add_right (by omega) _⟩
          rw [Tape.add_self, vr h (by omega), uk, Nat.succ_mul, Int.natCast_add]
        · intro j hj
          rw [Tape.add_other v (by omega), vr j (by omega), ur j hj, Tape.add_other t (by omega)]

/-- Enter the same procedure dynamically and account for its scheduled left move.
    Even when the guard is zero, both calls have the same continuation at the guard. -/
theorem dynamic {procs : List Body} {m : Nat} (hp : getProc? procs 1 = some (body m))
    {t : Tape} {h : Int} {xs : List Nat} (a : Cells t h xs)
    (n : Nat) (sel : t (h - n) = 1) (rest : Body) :
    ∃ t', Steps procs ⟨t, h - n, .dynCall n :: rest⟩ ⟨t', h - n, rest⟩ ∧
      Cells t' h (cascade m 1 xs) ∧ ∀ j > h, t' j = t j := by
  obtain ⟨u, ⟨_, hs⟩, hu, hr⟩ := run hp a (.schedMove n :: rest)
  have he : step procs ⟨t, h - n, .dynCall n :: rest⟩ =
      step procs ⟨t, h, .staticCall 1 :: .schedMove n :: rest⟩ := by
    simp [step, sel]
  refine ⟨u, ?_, hu, hr⟩
  apply Steps.trans _ (schedMove_step u h n rest)
  cases hs with
  | tail hstep htail => exact ⟨_, .tail (he.trans hstep) htail⟩

/-- In particular, `@@` at the leftmost 1 in the row `1, y, x` returns to that
    cell with the indicated power. Only its value and the empty left side matter. -/
theorem double_call {procs : List Body} {m x y : Nat} (hp : getProc? procs 1 = some (body m))
    {t : Tape} {h : Int} (a : Cells t h [x, y, 1]) (rest : Body) :
    ∃ t', Steps procs ⟨t, h - 2, .dynCall 2 :: rest⟩ ⟨t', h - 2, rest⟩ ∧
      Cells t' (h - 2) [m ^ (y * geom m x)] := by
  have h2 : h - 1 - 1 = h - (2 : Nat) := by omega
  have sel : t (h - (2 : Nat)) = 1 := by rw [← h2]; exact a.2.2.1
  obtain ⟨u, hs, hu, _⟩ := dynamic hp a 2 sel rest
  refine ⟨u, hs, ?_⟩
  rw [cascade_one] at hu
  simp only [cascade, Nat.one_mul] at hu
  rw [show h - 2 = h - 1 - 1 from h2.symm]
  exact hu.2.2

end Promo.Cascade
