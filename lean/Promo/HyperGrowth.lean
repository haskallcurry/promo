import Promo.Hyper
import Promo.Towers

namespace Promo.Hyper

open Towers (tower tower_ge)

private theorem tower_succ_exp (r x : Nat) :
    tower 2 (r + 1) x = 2 ^ tower 2 r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => exact ih (2 ^ x)

private theorem pow_lt_tower_succ {r x n : Nat} (h : n < tower 2 r x) :
    2 ^ n < tower 2 (r + 1) x := by
  rw [tower_succ_exp]
  exact Nat.pow_lt_pow_right (by decide) h

private theorem tower_mono (r : Nat) {x y : Nat} (h : x ≤ y) :
    tower 2 r x ≤ tower 2 r y := by
  induction r generalizing x y with
  | zero => exact h
  | succ r ih => exact ih (Nat.pow_le_pow_right (by decide) h)

private theorem tower_add (r s x : Nat) :
    tower 2 (r + s) x = tower 2 s (tower 2 r x) := by
  induction r generalizing x with
  | zero => rw [Nat.zero_add, tower]
  | succ r ih => simpa only [Nat.succ_add, tower] using ih (2 ^ x)

private theorem tower_le_tower {r s : Nat} (h : r ≤ s) (x : Nat) :
    tower 2 r x ≤ tower 2 s x := by
  have hs : r + (s - r) = s := by omega
  calc
    tower 2 r x ≤ tower 2 (s - r) (tower 2 r x) := tower_ge (by decide) _ _
    _ = tower 2 (r + (s - r)) x := (tower_add r (s - r) x).symm
    _ = tower 2 s x := congrArg (fun height => tower 2 height x) hs

private theorem two_pow_le_g {x : Nat} (hx : 1 ≤ x) : 2 ^ x ≤ g x := by
  have h : 2 ≤ 2 ^ x := Nat.pow_le_pow_right (n := 2) (by decide) hx
  rw [g_eq_pow]
  omega

private theorem le_scaled (value exponent : Nat) : value ≤ 2 ^ exponent * value := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right value (Nat.one_le_pow exponent 2 (by decide))

private theorem exp_le_g_scaled {n value exponent : Nat} (hn : 1 ≤ n) (hv : n ≤ value) :
    2 ^ n ≤ g (2 ^ exponent * value) :=
  have hs := Nat.le_trans hv (le_scaled value exponent)
  Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) hs)
    (two_pow_le_g (Nat.le_trans hn hs))

/-- A positive first argument `x` gives at least `x + 1` exponentiations on positive input. -/
theorem tower_succ_le_response (x : Nat) (hx : 1 ≤ x) {y : Nat} (hy : 1 ≤ y) :
    tower 2 (x + 1) y ≤ response x y := by
  induction x generalizing y with
  | zero => omega
  | succ x ih =>
    rw [tower_succ_exp]
    cases x with
    | zero =>
      rw [tower_succ_exp]
      simp only [response]
      exact exp_le_g_scaled (Nat.one_le_pow y 2 (by decide)) (two_pow_le_g hy)
    | succ k =>
      have hdouble : y ≤ 2 * y := by omega
      have hrec : tower 2 (k + 1 + 1) y ≤ response (k + 1) (2 * y) :=
        Nat.le_trans (tower_mono (k + 1 + 1) hdouble) (ih (by omega) (Nat.le_trans hy hdouble))
      have hpos : 1 ≤ tower 2 (k + 1 + 1) y :=
        Nat.le_trans hy (tower_ge (by decide) (k + 1 + 1) y)
      rw [response, ite_eq_right (Nat.succ_ne_zero _)]
      exact exp_le_g_scaled hpos hrec

theorem tower_le_response (x : Nat) {y : Nat} (hy : 1 ≤ y) :
    tower 2 x y ≤ response x y := by
  cases x with
  | zero => exact Nat.le_refl y
  | succ x =>
    exact Nat.le_trans (tower_le_tower (Nat.le_succ (x + 1)) y)
      (tower_succ_le_response (x + 1) (by omega) hy)

private theorem extend_tower_bound (r s : Nat) (hs : 1 ≤ s) {y : Nat}
    (h : tower 2 r 2 ≤ y) : tower 2 (r + (s + 1)) 2 ≤ response s y := by
  have hy : 1 ≤ y := Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_trans (tower_ge (by decide) r 2) h)
  rw [tower_add]
  exact Nat.le_trans (tower_mono (s + 1) h) (tower_succ_le_response s hs hy)

/-- The length-20 output is at least `2 ↑↑ 8`, where `2 ↑↑ 1 = 2`. -/
theorem tower_8_le_output20 : tower 2 7 2 ≤ output20 := by
  rw [output20]
  exact extend_tower_bound 2 4 (by decide) (tower_succ_le_response 1 (by decide) (by decide))

private theorem four_pow (x : Nat) : 4 ^ x = 2 ^ (2 * x) := (Nat.pow_mul 2 2 x).symm

private theorem twice_four_pow_lt_tower_succ {r x n : Nat} (h : 2 * n + 1 < tower 2 r x) :
    2 * 4 ^ n < tower 2 (r + 1) x := by
  rw [four_pow, Nat.mul_comm 2 (2 ^ (2 * n)), ← Nat.pow_succ]
  exact pow_lt_tower_succ h

private theorem four_pow_closed_lt_tower {n : Nat} (hn : 2 * n + 1 < tower 2 3 2) :
    4 ^ ((4 ^ (4 ^ n) - 1) / 3) < tower 2 7 2 := by
  have h4 : 2 * 4 ^ n < tower 2 4 2 := twice_four_pow_lt_tower_succ hn
  have h5 : 2 * 4 ^ n + 1 < tower 2 5 2 := by
    apply Nat.lt_of_le_of_lt h4
    rw [tower_succ_exp 4 2]
    exact Nat.lt_pow_self (by decide)
  have h6 : 2 * 4 ^ (4 ^ n) < tower 2 6 2 := twice_four_pow_lt_tower_succ h5
  have hquot : 2 * ((4 ^ (4 ^ n) - 1) / 3) ≤ 2 * 4 ^ (4 ^ n) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
  exact (four_pow ((4 ^ (4 ^ n) - 1) / 3)).symm ▸
    pow_lt_tower_succ (Nat.lt_of_le_of_lt hquot h6)

theorem output_4_0_lt_output20 : Towers.output 4 0 < output20 := by
  rw [Towers.output_4_0]
  exact Nat.lt_of_lt_of_le (four_pow_closed_lt_tower (n := 425) (by decide)) tower_8_le_output20

/-- The length-21 output is at least `2 ↑↑ 67`, where `2 ↑↑ 1 = 2`. -/
theorem tower_67_le_output21 : tower 2 66 2 ≤ output21 := by
  rw [output21]
  exact extend_tower_bound 5 60 (by decide) (tower_succ_le_response 4 (by decide) (by decide))

/-- The length-22 output is at least `2 ↑↑ (2^126 + 132)`, where `2 ↑↑ 1 = 2`. -/
theorem tower_pow126_add_132_le_output22 : tower 2 (2 ^ 126 + 131) 2 ≤ output22 := by
  have h2 : tower 2 2 2 ≤ response 1 2 := tower_succ_le_response 1 (by decide) (by decide)
  have h8 : tower 2 8 2 ≤ response 5 (response 1 2) := extend_tower_bound 2 5 (by decide) h2
  have h133 : tower 2 133 2 ≤ response 124 (response 5 (response 1 2)) :=
    extend_tower_bound 8 124 (by decide) h8
  have hp : (4 : Nat) ≤ 2 ^ 126 :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 2 ≤ 126)
  have h := extend_tower_bound 133 (2 ^ 126 - 3) (Nat.le_sub_of_add_le hp) h133
  have height (p : Nat) (hp : 4 ≤ p) : 133 + (p - 3 + 1) = p + 131 := by omega
  rw [height _ hp] at h
  rw [output22]
  exact h

theorem iBB_20_ge_tower_8 : IBBGe 20 (tower 2 7 2 : Int) :=
  ExactWitness.toIBBGe_of_le (Int.ofNat_le.mpr tower_8_le_output20) exact_20_hyper

theorem iBB_21_ge_tower_67 : IBBGe 21 (tower 2 66 2 : Int) :=
  ExactWitness.toIBBGe_of_le (Int.ofNat_le.mpr tower_67_le_output21) exact_21_hyper

theorem iBB_22_ge_tower_pow126_add_132 : IBBGe 22 (tower 2 (2 ^ 126 + 131) 2 : Int) :=
  ExactWitness.toIBBGe_of_le (Int.ofNat_le.mpr tower_pow126_add_132_le_output22) exact_22_hyper

theorem tower_10_le_output21 : tower 2 9 2 ≤ output21 :=
  Nat.le_trans (tower_le_tower (by decide : 9 ≤ 66) 2) tower_67_le_output21

theorem tower_32786_le_output22 : tower 2 32785 2 ≤ output22 :=
  have hp : 2 ^ 15 ≤ (2 : Nat) ^ 126 := Nat.pow_le_pow_right (by decide) (by decide : 15 ≤ 126)
  have hr : 32785 ≤ 2 ^ 126 + 131 := Nat.le_trans (by decide : 32785 ≤ 2 ^ 15 + 131)
    (Nat.add_le_add_right hp 131)
  Nat.le_trans (tower_le_tower hr 2) tower_pow126_add_132_le_output22

theorem iBB_21_ge_tower_10 : IBBGe 21 (tower 2 9 2 : Int) :=
  ExactWitness.toIBBGe_of_le (Int.ofNat_le.mpr tower_10_le_output21) exact_21_hyper

theorem iBB_22_ge_tower_32786 : IBBGe 22 (tower 2 32785 2 : Int) :=
  ExactWitness.toIBBGe_of_le (Int.ofNat_le.mpr tower_32786_le_output22) exact_22_hyper

private theorem two_pow_256_sub_two_lt_of_tower_bound {r y : Nat} (hr : 4 ≤ r)
    (ht : tower 2 r 2 ≤ y) : (2 : Int) ^ 256 - 2 < (y : Int) := by
  have h3 : 2 ^ 8 < tower 2 3 2 :=
    pow_lt_tower_succ (by decide : 8 < tower 2 2 2)
  have h4 : 2 ^ 256 < tower 2 4 2 := pow_lt_tower_succ h3
  have h : ((2 ^ 256 : Nat) : Int) < (y : Int) :=
    Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le h4 (Nat.le_trans (tower_le_tower hr 2) ht))
  rw [Int.natCast_pow] at h
  exact Int.lt_trans (Int.sub_lt_self _ (by decide)) h

theorem two_pow_256_sub_two_lt_output20 : (2 : Int) ^ 256 - 2 < (output20 : Int) :=
  two_pow_256_sub_two_lt_of_tower_bound (by decide) tower_8_le_output20

theorem two_pow_256_sub_two_lt_output21 : (2 : Int) ^ 256 - 2 < (output21 : Int) :=
  two_pow_256_sub_two_lt_of_tower_bound (by decide) tower_67_le_output21

end Promo.Hyper
