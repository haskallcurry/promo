import Promo.Semantics

namespace Promo

/-!
# Verified Execution Shortcuts for Promo v1

These lemmas prove exact algebraic summaries of common Promo v1 instruction sequences
and recursive procedures directly against the small-step `Steps` semantics.
They let Lean's kernel certify huge Busy Beaver witnesses (such as `iBB(21) ≥ 2^256 - 2`)
in milliseconds without unfolding billions of machine steps.
-/

namespace Steps

theorem add_step {procs : List Body} (t : Tape) (h d : Int) (rest : List Instr) :
    Steps procs ⟨t, h, .add d :: rest⟩ ⟨t.add h d, h, rest⟩ :=
  Steps.single (by rfl)

theorem move_step {procs : List Body} (t : Tape) (h d : Int) (rest : List Instr) :
    Steps procs ⟨t, h, .move d :: rest⟩ ⟨t, h + d, rest⟩ :=
  Steps.single (by rfl)

theorem schedMove_step {procs : List Body} (t : Tape) (h : Int) (n : Nat) (rest : List Instr) :
    Steps procs ⟨t, h, .schedMove n :: rest⟩ ⟨t, h - n, rest⟩ :=
  Steps.single (by rfl)

theorem staticCall_skip_zero {procs : List Body} (t : Tape) (h : Int) (k : Nat) (rest : List Instr)
    (hz : t h = 0) :
    Steps procs ⟨t, h, .staticCall k :: rest⟩ ⟨t, h, rest⟩ :=
  Steps.single (by simp [step, hz])

theorem staticCall_enter {procs : List Body} (t : Tape) (h : Int) (k : Nat) (body rest : List Instr)
    (hnz : t h ≠ 0) (hget : getProc? procs k = some body) :
    Steps procs ⟨t, h, .staticCall k :: rest⟩ ⟨t, h, body ++ rest⟩ :=
  Steps.single (by simp [step, hnz, hget])

theorem dynCall_enter {procs : List Body} (t : Tape) (h : Int) (n : Nat) (k : Nat)
    (body rest : List Instr)
    (hk : t h = (k : Int)) (hnz : t (h + n) ≠ 0) (hget : getProc? procs k = some body) :
    Steps procs ⟨t, h, .dynCall n :: rest⟩ ⟨t, h + n, body ++ .schedMove n :: rest⟩ :=
  Steps.single (by simp [step, hk, hnz, hget])

theorem dynCall_skip_absent {procs : List Body} (t : Tape) (h : Int) (n : Nat) (k : Nat)
    (rest : List Instr)
    (hk : t h = (k : Int)) (hget : getProc? procs k = none) :
    Steps procs ⟨t, h, .dynCall n :: rest⟩ ⟨t, h + n, .schedMove n :: rest⟩ :=
  Steps.single (by
    by_cases hnz : t (h + n) ≠ 0
    · simp [step, hk, hnz, hget]
    · simp [step, hnz])

theorem dynCall_skip_zero {procs : List Body} (t : Tape) (h : Int) (n : Nat) (rest : List Instr)
    (hz : t (h + n) = 0) :
    Steps procs ⟨t, h, .dynCall n :: rest⟩ ⟨t, h + n, .schedMove n :: rest⟩ :=
  Steps.single (by simp [step, hz])

/-- Executing `n` consecutive `+` instructions adds `n` to the current cell. -/
theorem add_ones (procs : List Body) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) :
    Steps procs ⟨t, h, List.replicate n (.add 1) ++ rest⟩ ⟨t.add h (n : Int), h, rest⟩ := by
  induction n generalizing t with
  | zero =>
    simp [Tape.add_zero_eq]
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.add_step t h 1 _)
    have hrest := ih (t.add h 1)
    rw [Tape.add_add_self] at hrest
    have heq : (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Executing `n` consecutive `-` instructions subtracts `n` from the current cell. -/
theorem sub_ones (procs : List Body) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) :
    Steps procs ⟨t, h, List.replicate n (.add (-1)) ++ rest⟩ ⟨t.add h (-(n : Int)), h, rest⟩ := by
  induction n generalizing t with
  | zero =>
    simp [Tape.add_zero_eq]
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.add_step t h (-1) _)
    have hrest := ih (t.add h (-1))
    rw [Tape.add_add_self] at hrest
    have heq : (-1 : Int) + -(k : Int) = -((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Executing `n` consecutive `>` instructions moves the head right by `n`. -/
theorem move_rights (procs : List Body) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) :
    Steps procs ⟨t, h, List.replicate n (.move 1) ++ rest⟩ ⟨t, h + (n : Int), rest⟩ := by
  induction n generalizing h with
  | zero =>
    simp
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.move_step t h 1 _)
    have hrest := ih (h + 1)
    have heq : h + 1 + (k : Int) = h + ((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Executing `n` consecutive `<` instructions moves the head left by `n`. -/
theorem move_lefts (procs : List Body) (n : Nat) (t : Tape) (h : Int) (rest : List Instr) :
    Steps procs ⟨t, h, List.replicate n (.move (-1)) ++ rest⟩ ⟨t, h - (n : Int), rest⟩ := by
  induction n generalizing h with
  | zero =>
    simp
    exact Steps.refl _ _
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Steps.trans (Steps.move_step t h (-1) _)
    have hrest := ih (h + (-1))
    have heq : h + (-1) - (k : Int) = h - ((k + 1 : Nat) : Int) := by omega
    rw [heq] at hrest
    exact hrest

/-- Verified linear multiplier procedure:
    If procedure `p` has body `[-, staticCall p, +^m]`, then calling `staticCall p`
    on a cell holding nonnegative integer `x : Nat` sets that cell to `m * x`
    and leaves all other cells and the head unchanged. -/
theorem mul_proc_spec {procs : List Body} {p m : Nat}
    (hproc : getProc? procs p = some (.add (-1) :: .staticCall p :: List.replicate m (.add 1)))
    (x : Nat) (t : Tape) (h : Int) (hx : t h = (x : Int)) (rest : List Instr) :
    Steps procs ⟨t, h, .staticCall p :: rest⟩ ⟨t.set h ((m * x : Nat) : Int), h, rest⟩ := by
  induction x generalizing t rest with
  | zero =>
    have hs := Steps.staticCall_skip_zero (procs := procs) t h p rest (by simpa using hx)
    have ht : t.set h ((m * 0 : Nat) : Int) = t := by
      simp [← hx, Tape.set_eq_self]
    rw [ht]
    exact hs
  | succ k ih =>
    have hnz : t h ≠ 0 := by omega
    apply Steps.trans (Steps.staticCall_enter t h p _ rest hnz hproc)
    simp only [List.cons_append]
    -- Step 1: decrement cell h from k+1 to k
    apply Steps.trans (Steps.add_step t h (-1) _)
    -- Step 2: recursive call on k
    have hx' : (t.add h (-1)) h = (k : Int) := by
      simp [hx]; omega
    have hrec := ih (t.add h (-1)) hx' (List.replicate m (.add 1) ++ rest)
    apply Steps.trans hrec
    -- Step 3: add m ones
    apply Steps.trans (Steps.add_ones procs m _ h rest)
    -- Simplify tape
    have ht : ((t.add h (-1)).set h ((m * k : Nat) : Int)).add h (m : Int) =
              t.set h ((m * (k + 1) : Nat) : Int) := by
      rw [Tape.add_eq_set, Tape.add_eq_set, Tape.set_set_self, Tape.set_set_self]
      simp only [Tape.set_self]
      have hmul : ((m * k : Nat) : Int) + (m : Int) = ((m * (k + 1) : Nat) : Int) := by
        rw [Nat.mul_succ]; push_cast; omega
      rw [hmul]
    rw [ht]
    exact Steps.refl _ _

/-- Iterated affine recurrence `iterAffine m k`: `f(0) = 0`, `f(k+1) = m * (f(k) + 1)`.
    For `m = 2`, `iterAffine 2 k = 2^(k+1) - 2`.
    For `m = 3`, `iterAffine 3 k = (3^(k+1) - 3) / 2`. -/
def iterAffine (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => m * (iterAffine m k + 1)

theorem iterAffine_two (k : Nat) : iterAffine 2 k + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [iterAffine]
    have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem iterAffine_two_eq (k : Nat) : iterAffine 2 k = 2 ^ (k + 1) - 2 := by
  have := iterAffine_two k
  omega

/-- Verified exponential affine-iteration procedure:
    If procedure `p` has body `[-, staticCall p, +, staticCall q]` and procedure `q`
    multiplies the current cell by `m` on nonnegative inputs, then calling `staticCall p`
    on a cell holding `x : Nat` sets that cell to `iterAffine m x`. -/
theorem affine_proc_spec {procs : List Body} {p q m : Nat}
    (hp : getProc? procs p = some [.add (-1), .staticCall p, .add 1, .staticCall q])
    (hq : ∀ (y : Nat) (t : Tape) (h : Int) (rest : List Instr),
        t h = (y : Int) →
        Steps procs ⟨t, h, .staticCall q :: rest⟩ ⟨t.set h ((m * y : Nat) : Int), h, rest⟩)
    (x : Nat) (t : Tape) (h : Int) (hx : t h = (x : Int)) (rest : List Instr) :
    Steps procs ⟨t, h, .staticCall p :: rest⟩ ⟨t.set h ((iterAffine m x : Nat) : Int), h, rest⟩ := by
  induction x generalizing t rest with
  | zero =>
    have hs := Steps.staticCall_skip_zero (procs := procs) t h p rest (by simpa using hx)
    have ht : t.set h ((iterAffine m 0 : Nat) : Int) = t := by
      simp [iterAffine, ← hx, Tape.set_eq_self]
    rw [ht]
    exact hs
  | succ k ih =>
    have hnz : t h ≠ 0 := by omega
    apply Steps.trans (Steps.staticCall_enter t h p _ rest hnz hp)
    simp only [List.cons_append, List.nil_append]
    -- Step 1: decrement cell h from k+1 to k
    apply Steps.trans (Steps.add_step t h (-1) _)
    -- Step 2: recursive call on k
    have hx' : (t.add h (-1)) h = (k : Int) := by
      simp [hx]; omega
    apply Steps.trans (ih (t.add h (-1)) hx' (.add 1 :: .staticCall q :: rest))
    -- Step 3: add 1
    apply Steps.trans (Steps.add_step _ h 1 _)
    -- Step 4: call multiplier q
    have hy : (((t.add h (-1)).set h ((iterAffine m k : Nat) : Int)).add h 1) h =
              ((iterAffine m k + 1 : Nat) : Int) := by
      simp
    apply Steps.trans (hq (iterAffine m k + 1) _ h rest hy)
    -- Collapse nested sets/adds on h
    have ht : ((((t.add h (-1)).set h ((iterAffine m k : Nat) : Int)).add h 1).set h
                ((m * (iterAffine m k + 1) : Nat) : Int)) =
              t.set h ((iterAffine m (k + 1) : Nat) : Int) := by
      simp only [iterAffine, Tape.add_eq_set, Tape.set_set_self]
    rw [ht]
    exact Steps.refl _ _

end Steps

end Promo
