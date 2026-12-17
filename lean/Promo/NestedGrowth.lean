import Promo.NestedRecords
import Promo.HyperUpper
import Promo.Towers

namespace Promo.NestedRecords

open DriftRecords (a f)
open Towers (tower tower_ge)

private theorem tower_succ_exp (r x : Nat) :
    tower 2 (r + 1) x = 2 ^ tower 2 r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => exact ih (2 ^ x)

private theorem tower_add (r s x : Nat) :
    tower 2 (r + s) x = tower 2 s (tower 2 r x) := by
  induction r generalizing x with
  | zero => rw [Nat.zero_add, tower]
  | succ r ih => simpa only [Nat.succ_add, tower] using ih (2 ^ x)

private theorem tower_le_height {r s : Nat} (h : r ≤ s) (x : Nat) :
    tower 2 r x ≤ tower 2 s x := by
  have he : r + (s - r) = s := by omega
  calc
    tower 2 r x ≤ tower 2 (s - r) (tower 2 r x) := tower_ge (by decide) _ _
    _ = tower 2 (r + (s - r)) x := (tower_add r (s - r) x).symm
    _ = tower 2 s x := congrArg (fun height => tower 2 height x) he

private theorem tower_lt_height {r s : Nat} (h : r < s) (x : Nat) :
    tower 2 r x < tower 2 s x := by
  have hs : tower 2 r x < tower 2 (r + 1) x := by
    rw [tower_succ_exp]
    exact Nat.lt_pow_self (by decide)
  exact Nat.lt_of_lt_of_le hs (tower_le_height h x)

private theorem tower_mono_seed (r : Nat) {x y : Nat} (h : x ≤ y) :
    tower 2 r x ≤ tower 2 r y := by
  induction r generalizing x y with
  | zero => exact h
  | succ r ih => exact ih (Nat.pow_le_pow_right (by decide) h)

private theorem twice_le_pow (x : Nat) : 2 * x ≤ 2 ^ x := by
  cases x with
  | zero => decide
  | succ x =>
    rw [Nat.pow_succ]
    have h : x < 2 ^ x := Nat.lt_pow_self (by decide)
    omega

private theorem add_twice_le_tower {x : Nat} (hx : 2 ≤ x) (r : Nat) :
    x + 2 * r ≤ tower 2 r x := by
  induction r with
  | zero => simp [tower]
  | succ r ih =>
    rw [tower_succ_exp]
    have h := twice_le_pow (tower 2 r x)
    omega

private theorem pow_le_a (x : Nat) : 2 ^ x ≤ a x := by
  rw [DriftRecords.a_eq_pow, Nat.pow_succ]
  have h : x < 2 ^ x := Nat.lt_pow_self (by decide)
  omega

private theorem pow_le_f {x : Nat} (hx : 1 ≤ x) : 2 ^ x ≤ f x := by
  rw [DriftRecords.f_eq_pow, Nat.pow_succ]
  have h : 2 ≤ 2 ^ x := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hx
  omega

private theorem a_le_pow (x : Nat) : a x ≤ 2 ^ (x + 1) := by
  rw [DriftRecords.a_eq_pow]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)

private theorem f_le_pow (x : Nat) : f x ≤ 2 ^ (x + 1) := by
  rw [DriftRecords.f_eq_pow]
  exact Nat.sub_le _ _

theorem argument_succ_eq_pow (k i : Nat) :
    argument k (i + 1) = 2 ^ (argument k i + 2) - 1 - argument k i + k := by
  let b := argument k i
  change a b + f b + 2 + k = 2 ^ (b + 2) - 1 - b + k
  rw [DriftRecords.a_eq_pow, DriftRecords.f_eq_pow, Nat.pow_succ 2 (b + 1)]
  have h : b + 1 < 2 ^ (b + 1) := Nat.lt_pow_self (by decide)
  omega

private theorem pow_le_argument_succ (k i : Nat) : 2 ^ argument k i ≤ argument k (i + 1) := by
  dsimp only [argument]
  have h := pow_le_a (argument k i)
  omega

private theorem argument_le_succ (k i : Nat) : argument k i ≤ argument k (i + 1) :=
  Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self (n := argument k i) (by decide : 2 ≤ 2)))
    (pow_le_argument_succ k i)

private theorem argument_mono (k : Nat) {i j : Nat} (h : i ≤ j) : argument k i ≤ argument k j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (argument_le_succ k _)

private theorem seed_ge_26 {k : Nat} (hk : 1 ≤ k) : 26 ≤ argument k 0 := by
  by_cases he : k = 1
  · subst k
    decide
  · have hpow : 16 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)
    have ha := pow_le_a (k + 2)
    have hf := pow_le_f (show 1 ≤ k + 2 by omega)
    dsimp only [argument]
    omega

private theorem seed_ge_k_add_three (k : Nat) : k + 3 ≤ argument k 0 := by
  have h : k + 2 < 2 ^ (k + 2) := Nat.lt_pow_self (by decide)
  have ha := pow_le_a (k + 2)
  dsimp only [argument]
  omega

private theorem tower_le_argument (k i : Nat) :
    tower 2 i (argument k 0) ≤ argument k i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [tower_succ_exp]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ih) (pow_le_argument_succ k i)

private theorem linear_le_height {k : Nat} (hk : 1 ≤ k) : 26 + 2 * (k - 1) ≤ height k := by
  have h := seed_ge_26 hk
  calc
    26 + 2 * (k - 1) ≤ argument k 0 + 2 * (k - 1) := Nat.add_le_add_right h _
    _ ≤ tower 2 (k - 1) (argument k 0) := add_twice_le_tower (by omega) _
    _ ≤ height k := tower_le_argument k (k - 1)

theorem height_le_height_iter {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    height k ≤ heightIter k r := by
  have h := linear_le_height hk
  cases r with
  | zero => omega
  | succ r =>
    conv =>
      rhs
      unfold heightIter
      whnf
    generalize he : argument k (k - 1) = x
    have hx : height k ≤ x := he ▸ Nat.le_refl (height k)
    clear he hr
    induction r generalizing x with
    | zero => exact hx
    | succ r ih =>
      have hnext : height k ≤ argument k (x - 1) := argument_mono k (by omega)
      exact ih _ hnext

theorem height_le_heightTwice {k : Nat} (hk : 1 ≤ k) : height k ≤ heightTwice k :=
  height_le_height_iter (r := 2) hk (by decide)

private theorem tower_le_final_selector {k h : Nat} (hh : 2 ≤ h) :
    tower 2 (h - 1) (argument k 0) ≤ a (argument k (h - 2)) := by
  rw [show h - 1 = h - 2 + 1 by omega, tower_succ_exp]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (tower_le_argument k (h - 2)))
    (pow_le_a (argument k (h - 2)))

/-- Each intermediate call and the final selector contribute at least one exponentiation. -/
theorem tower_le_output_iter {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    tower 2 (heightIter k r - 1) (argument k 0) ≤ outputIter k r :=
  have h := Nat.le_trans (linear_le_height hk) (height_le_height_iter hk hr)
  tower_le_final_selector (k := k) (h := heightIter k r) (by omega)

theorem tower_le_output {k : Nat} (hk : 1 ≤ k) :
    tower 2 (height k - 1) (argument k 0) ≤ output k :=
  tower_le_output_iter (r := 1) hk (by decide)

theorem tower_le_output_twice {k : Nat} (hk : 1 ≤ k) :
    tower 2 (heightTwice k - 1) (argument k 0) ≤ outputTwice k :=
  tower_le_output_iter (r := 2) hk (by decide)

private theorem exact_witness_of_positive {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ExactWitness (k + 13 + 3 * r) (outputIter k r : Int) := by
  have hw := exact_witness_iter (k - 1) (r - 1)
  rw [show k - 1 + 1 = k by omega, show r - 1 + 1 = r by omega,
    show k - 1 + 17 + 3 * (r - 1) = k + 13 + 3 * r by omega] at hw
  exact hw

theorem iBB_ge_tower_iter {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    IBBGe (k + 13 + 3 * r) (tower 2 (heightIter k r - 1) (argument k 0) : Int) :=
  (exact_witness_of_positive hk hr).toIBBGe_of_le (Int.ofNat_le.mpr (tower_le_output_iter hk hr))

theorem iBB_ge_tower {k : Nat} (hk : 1 ≤ k) :
    IBBGe (k + 16) (tower 2 (height k - 1) (argument k 0) : Int) :=
  iBB_ge_tower_iter (r := 1) hk (by decide)

theorem iBB_ge_tower_twice {k : Nat} (hk : 1 ≤ k) :
    IBBGe (k + 19) (tower 2 (heightTwice k - 1) (argument k 0) : Int) :=
  iBB_ge_tower_iter (r := 2) hk (by decide)

theorem height_one : height 1 = 26 := rfl

theorem height_two : height 2 = 2 ^ 59 - 56 := rfl

theorem argument_three_one : argument 3 1 = 2 ^ 122 - 118 := by
  have h (p : Nat) (hp : 121 ≤ p) : p - 1 - 120 + 3 = p - 118 := by omega
  have hp : (121 : Nat) ≤ 2 ^ 122 := Nat.le_trans (by decide : 121 ≤ 2 ^ 7)
    (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 7 ≤ 122))
  calc
    argument 3 1 = 2 ^ (argument 3 0 + 2) - 1 - argument 3 0 + 3 := argument_succ_eq_pow 3 0
    _ = 2 ^ (120 + 2) - 1 - 120 + 3 :=
      congrArg (fun b => 2 ^ (b + 2) - 1 - b + 3) (show argument 3 0 = 120 from rfl)
    _ = 2 ^ 122 - 118 := h (2 ^ 122) hp

private theorem height_eq_of_succ_index (k i : Nat) (h : k - 1 = i + 1) :
    height k = 2 ^ (argument k i + 2) - 1 - argument k i + k := calc
  height k = argument k (k - 1) := rfl
  _ = argument k (i + 1) := congrArg (argument k) h
  _ = 2 ^ (argument k i + 2) - 1 - argument k i + k := argument_succ_eq_pow k i

theorem height_three : height 3 = 2 ^ (argument 3 1 + 2) - 1 - argument 3 1 + 3 :=
  height_eq_of_succ_index 3 1 rfl

private theorem two_pow_256_le_argument_two {k : Nat} (hk : 1 ≤ k) : 2 ^ 256 ≤ argument k 2 := by
  have hseed := seed_ge_26 hk
  have h1 : 256 ≤ argument k 1 :=
    Nat.le_trans (Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega))
      (pow_le_argument_succ k 0)
  exact Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) h1) (pow_le_argument_succ k 1)

theorem two_pow_256_le_height {k : Nat} (hk : 3 ≤ k) : 2 ^ 256 ≤ height k :=
  Nat.le_trans (two_pow_256_le_argument_two (by omega : 1 ≤ k))
    (argument_mono k (j := k - 1) (by omega))

theorem two_pow_256_le_height_twice {k : Nat} (hk : 1 ≤ k) : 2 ^ 256 ≤ heightTwice k :=
  have h := linear_le_height hk
  Nat.le_trans (two_pow_256_le_argument_two hk) (argument_mono k (j := height k - 1) (by omega))

private theorem tetration_le_of_lower {x h y : Nat} (hx : 16 ≤ x) (hh : 2 ≤ h)
    (hlower : tower 2 (h - 1) x ≤ y) : tower 2 (h + 1) 2 ≤ y := by
  calc
    tower 2 (h + 1) 2 = tower 2 (2 + (h - 1)) 2 := congrArg (fun height => tower 2 height 2) (by omega)
    _ = tower 2 (h - 1) (tower 2 2 2) := tower_add 2 (h - 1) 2
    _ ≤ tower 2 (h - 1) x := tower_mono_seed _ hx
    _ ≤ y := hlower

/-- With the convention `2 ↑↑ 1 = 2`, the output is at least `2 ↑↑ (heightIter k r + 2)`. -/
theorem tetration_le_output_iter {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    tower 2 (heightIter k r + 1) 2 ≤ outputIter k r :=
  have hseed := seed_ge_26 hk
  have hh := Nat.le_trans (linear_le_height hk) (height_le_height_iter hk hr)
  tetration_le_of_lower (by omega) (by omega) (tower_le_output_iter hk hr)

theorem iBB_ge_tetration_iter {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    IBBGe (k + 13 + 3 * r) (tower 2 (heightIter k r + 1) 2 : Int) :=
  (exact_witness_of_positive hk hr).toIBBGe_of_le (Int.ofNat_le.mpr (tetration_le_output_iter hk hr))

theorem tetration_le_output {k : Nat} (hk : 1 ≤ k) : tower 2 (height k + 1) 2 ≤ output k :=
  tetration_le_output_iter (r := 1) hk (by decide)

theorem tetration_le_output_twice {k : Nat} (hk : 1 ≤ k) :
    tower 2 (heightTwice k + 1) 2 ≤ outputTwice k :=
  tetration_le_output_iter (r := 2) hk (by decide)

theorem tower_28_le_output_one : tower 2 27 2 ≤ output 1 :=
  have h : height 1 + 1 = 27 := congrArg (· + 1) height_one
  h ▸ tetration_le_output (k := 1) (by decide)

theorem tower_pow59_sub_54_le_output_two : tower 2 (2 ^ 59 - 55) 2 ≤ output 2 :=
  have he (p : Nat) (hp : 56 ≤ p) : p - 56 + 1 = p - 55 := by omega
  ((congrArg (· + 1) height_two).trans (he (2 ^ 59) (by decide))) ▸
    tetration_le_output (k := 2) (by decide)

theorem tower_pow256_add_two_le_output {k : Nat} (hk : 3 ≤ k) :
    tower 2 (2 ^ 256 + 1) 2 ≤ output k :=
  Nat.le_trans (tower_le_height (Nat.add_le_add_right (two_pow_256_le_height hk) 1) 2)
    (tetration_le_output (by omega))

theorem tower_pow256_add_two_le_output_twice {k : Nat} (hk : 1 ≤ k) :
    tower 2 (2 ^ 256 + 1) 2 ≤ outputTwice k :=
  Nat.le_trans (tower_le_height (Nat.add_le_add_right (two_pow_256_le_height_twice hk) 1) 2)
    (tetration_le_output_twice hk)

/-- Every exact length from 19 has a witness reaching `2 ↑↑ (2^256 + 2)`. -/
theorem iBB_ge_tower_pow256_add_two {n : Nat} (hn : 19 ≤ n) :
    IBBGe n (tower 2 (2 ^ 256 + 1) 2 : Int) := by
  let k := n - 16
  have hk : 3 ≤ k := by omega
  rw [← show k + 13 + 3 * 1 = n by omega]
  exact (exact_witness_of_positive (k := k) (r := 1) (by omega) (by decide)).toIBBGe_of_le
    (Int.ofNat_le.mpr (tower_pow256_add_two_le_output hk))

private theorem drift_step_le_tower {b d m : Nat} (hb : b ≤ m) (hd : d ≤ m) (hm : 3 ≤ m) :
    a b + f b + 2 + d ≤ tower 2 2 m := by
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.add_le_add_right hb 1)
  have ha := Nat.le_trans (a_le_pow b) hpow
  have hf := Nat.le_trans (f_le_pow b) hpow
  have hsum : a b + f b ≤ 2 ^ (m + 2) := by rw [Nat.pow_succ 2 (m + 1)]; omega
  have hparam : 2 + d ≤ 2 ^ (m + 2) :=
    Nat.le_trans (by omega) (Nat.le_of_lt (Nat.lt_pow_self (n := m + 2) (by decide)))
  have hroom : m + 3 ≤ 2 ^ m := by have h := twice_le_pow m; omega
  calc
    a b + f b + 2 + d ≤ 2 ^ (m + 3) := by rw [Nat.pow_succ 2 (m + 2)]; omega
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) hroom
    _ = tower 2 2 m := rfl

private theorem drift_argument_le_tower {d m : Nat} (hd : d ≤ m) (hm : 3 ≤ m)
    (hseed : DriftRecords.argument d 0 ≤ m) (i : Nat) :
    DriftRecords.argument d i ≤ tower 2 (2 * i) m := by
  induction i with
  | zero => exact hseed
  | succ i ih =>
    rw [Nat.mul_succ, tower_add]
    dsimp only [DriftRecords.argument]
    have ht := tower_ge (m := 2) (by decide) (2 * i) m
    exact drift_step_le_tower ih (Nat.le_trans hd ht) (Nat.le_trans hm ht)

private theorem drift_output_le_tower {d m : Nat} (hd : d ≤ m) (hm : 3 ≤ m)
    (hseed : DriftRecords.argument d 0 ≤ m) :
    DriftRecords.output d ≤ tower 2 (2 * (d - 2) + 2) m := by
  rw [DriftRecords.output, tower_add]
  have hi := drift_argument_le_tower hd hm hseed (d - 2)
  have ht := tower_ge (m := 2) (by decide) (2 * (d - 2)) m
  have hp := twice_le_pow (tower 2 (2 * (d - 2)) m)
  have hroom : DriftRecords.argument d (d - 2) + 1 ≤ 2 ^ tower 2 (2 * (d - 2)) m := by omega
  exact Nat.le_trans (a_le_pow _) (Nat.pow_le_pow_right (n := 2) (by decide) hroom)

private theorem drift_lt_tower {k d h : Nat} (hk : 1 ≤ k) (hd : d ≤ k + 6)
    (hh : 26 + 2 * (k - 1) ≤ h) :
    DriftRecords.output d < tower 2 (h - 1) (argument k 0) := by
  let b := argument k 0
  have hb : 26 ≤ b := seed_ge_26 hk
  have hbk : k + 3 ≤ b := seed_ge_k_add_three k
  have ht := add_twice_le_tower (x := b) (by omega) 4
  have ht' := add_twice_le_tower (x := b) (by omega) 3
  have hseed : DriftRecords.argument d 0 ≤ tower 2 4 b := calc
    DriftRecords.argument d 0 ≤ 2 ^ (d + 2 + 1) := a_le_pow (d + 2)
    _ ≤ 2 ^ tower 2 3 b := Nat.pow_le_pow_right (by decide) (by omega)
    _ = tower 2 4 b := (tower_succ_exp 3 b).symm
  calc
    DriftRecords.output d ≤ tower 2 (2 * (d - 2) + 2) (tower 2 4 b) :=
      drift_output_le_tower (by omega) (by omega) hseed
    _ = tower 2 (4 + (2 * (d - 2) + 2)) b := (tower_add 4 _ b).symm
    _ < tower 2 (h - 1) b := tower_lt_height (by omega) b

theorem drift_output_lt_output {k : Nat} (hk : 1 ≤ k) : DriftRecords.output (k + 3) < output k :=
  Nat.lt_of_lt_of_le (drift_lt_tower (d := k + 3) hk (by omega) (linear_le_height hk))
    (tower_le_output hk)

theorem drift_output_lt_output_twice {k : Nat} (hk : 1 ≤ k) :
    DriftRecords.output (k + 6) < outputTwice k :=
  have hh := Nat.le_trans (linear_le_height hk) (height_le_heightTwice hk)
  Nat.lt_of_lt_of_le (drift_lt_tower (d := k + 6) hk (by omega) hh) (tower_le_output_twice hk)

private theorem hyper_tower_lt_of_lower {k h y : Nat} (hk : 1 ≤ k) (hh : 2 ^ 256 ≤ h)
    (hlower : tower 2 (h - 1) (argument k 0) ≤ y) : tower 2 (2 ^ 131) 26 < y := by
  have hsmall : 2 ^ 131 + 2 ≤ 2 ^ 132 := by
    have h : 2 ≤ 2 ^ 131 := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by decide)
    rw [Nat.pow_succ 2 131]
    omega
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 132 ≤ 256)
  have hheight : 2 ^ 131 < h - 1 := by omega
  calc
    tower 2 (2 ^ 131) 26 ≤ tower 2 (2 ^ 131) (argument k 0) := tower_mono_seed _ (seed_ge_26 hk)
    _ < tower 2 (h - 1) (argument k 0) := tower_lt_height hheight _
    _ ≤ y := hlower

theorem hyper_output21_lt_output_twice {k : Nat} (hk : 1 ≤ k) : Hyper.output21 < outputTwice k :=
  Nat.lt_of_le_of_lt Hyper.output21_le_tower
    (hyper_tower_lt_of_lower hk (two_pow_256_le_height_twice hk) (tower_le_output_twice hk))

theorem hyper_output22_lt_output_twice {k : Nat} (hk : 1 ≤ k) : Hyper.output22 < outputTwice k :=
  Nat.lt_of_le_of_lt Hyper.output22_le_tower
    (hyper_tower_lt_of_lower hk (two_pow_256_le_height_twice hk) (tower_le_output_twice hk))

end Promo.NestedRecords
