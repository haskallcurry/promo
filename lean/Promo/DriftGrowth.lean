import Promo.DriftRecords
import Promo.Hyper
import Promo.Towers

namespace Promo.DriftRecords

open Towers (tower tower_ge)

private theorem tower_succ_exp (r x : Nat) :
    tower 2 (r + 1) x = 2 ^ tower 2 r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => exact ih (2 ^ x)

private theorem tower_strict_mono (r : Nat) {x y : Nat} (h : x < y) :
    tower 2 r x < tower 2 r y := by
  induction r generalizing x y with
  | zero => exact h
  | succ r ih => exact ih (Nat.pow_lt_pow_right (by decide) h)

private theorem tower_add (r s x : Nat) :
    tower 2 (r + s) x = tower 2 s (tower 2 r x) := by
  induction r generalizing x with
  | zero => rw [Nat.zero_add, tower]
  | succ r ih => simpa only [Nat.succ_add, tower] using ih (2 ^ x)

private theorem tower_le_tower (r s x : Nat) : tower 2 r x ≤ tower 2 (r + s) x := by
  rw [tower_add]
  exact tower_ge (by decide) _ _

private theorem pow_lt_tower_succ {r x n : Nat} (h : n < tower 2 r x) :
    2 ^ n < tower 2 (r + 1) x := by
  rw [tower_succ_exp]
  exact Nat.pow_lt_pow_right (by decide) h

private theorem pow_le_tower (r x : Nat) : 2 ^ x ≤ tower 2 (r + 1) x := by
  rw [tower_succ_exp]
  exact Nat.pow_le_pow_right (by decide) (tower_ge (by decide) r x)

private theorem pow_le_a (x : Nat) : 2 ^ x ≤ a x := by
  rw [a_eq_pow, Nat.pow_succ]
  have h : x < 2 ^ x := Nat.lt_pow_self (by decide)
  omega

theorem argument_succ_eq_pow (k i : Nat) :
    argument k (i + 1) = 2 ^ (argument k i + 2) - 1 - argument k i + k := by
  let b := argument k i
  change a b + f b + 2 + k = 2 ^ (b + 2) - 1 - b + k
  rw [a_eq_pow, f_eq_pow, Nat.pow_succ 2 (b + 1)]
  have h : b + 1 < 2 ^ (b + 1) := Nat.lt_pow_self (by decide)
  omega

private theorem tower_le_argument (k i : Nat) : tower 2 i (a (k + 2)) ≤ argument k i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [tower_succ_exp]
    dsimp only [argument]
    have h := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) ih)
      (pow_le_a (argument k i))
    omega

/-- The `k - 2` intermediate calls and final selector each add an exponentiation. -/
theorem tower_le_output {k : Nat} (hk : 2 ≤ k) :
    tower 2 (k - 1) (a (k + 2)) ≤ output k := by
  rw [output, show k - 1 = k - 2 + 1 by omega, tower_succ_exp]
  exact Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) (tower_le_argument k (k - 2)))
    (pow_le_a (argument k (k - 2)))

theorem iBB_ge_tower {k : Nat} (hk : 2 ≤ k) :
    IBBGe (k + 13) (tower 2 (k - 1) (a (k + 2)) : Int) := by
  have hw := exact_witness (k - 2)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 15 = k + 13 by omega] at hw
  exact hw.toIBBGe_of_le (Int.ofNat_le.mpr (tower_le_output hk))

theorem output_two : output 2 = 268435428 := rfl

theorem output_three : output 3 = a (2 ^ 60 - 56) :=
  congrArg a (show argument 3 1 = 2 ^ 60 - 56 from rfl)

theorem old_output15_lt_output_two : 1092 < output 2 := by
  rw [output_two]
  decide

theorem old_output16_lt_output_three : 265716 < output 3 := by
  have h : 265716 < 2 ^ (a 5) := Nat.lt_of_lt_of_le (by decide : 265716 < 2 ^ 19)
    (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 19 ≤ a 5))
  calc
    265716 < 2 ^ (a 5) := h
    _ ≤ tower 2 2 (a 5) := pow_le_tower 1 (a 5)
    _ ≤ output 3 := tower_le_output (k := 3) (by decide)

private theorem three_pow_le_two_pow (x : Nat) : 3 ^ x ≤ 2 ^ (2 * x) := calc
  3 ^ x ≤ 4 ^ x := Nat.pow_le_pow_left (by decide) _
  _ = 2 ^ (2 * x) := (Nat.pow_mul 2 2 x).symm

theorem three_pow_52_lt_output_four : 3 ^ 52 < output 4 := by
  have h : 3 ^ 52 < 2 ^ (a 6) := Nat.lt_of_le_of_lt (three_pow_le_two_pow 52)
    (Nat.pow_lt_pow_right (a := 2) (by decide) (by decide : 104 < a 6))
  calc
    3 ^ 52 < 2 ^ (a 6) := h
    _ ≤ tower 2 3 (a 6) := pow_le_tower 2 (a 6)
    _ ≤ output 4 := tower_le_output (k := 4) (by decide)

private theorem two_pow_closed_lt_tower {x y : Nat} (h : x < tower 2 2 y) :
    2 ^ (2 ^ x - 1) < tower 2 4 y :=
  pow_lt_tower_succ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (pow_lt_tower_succ h))

theorem tower_output_2_0_lt_output_five : Towers.output 2 0 < output 5 := by
  have h : 512 < 2 ^ (a 7) := Nat.pow_lt_pow_right (a := 2) (m := 9) (by decide) (by decide)
  have ht := two_pow_closed_lt_tower (x := 512) (y := a 7)
    (Nat.lt_of_lt_of_le h (pow_le_tower 1 (a 7)))
  rw [Towers.output_2_0]
  exact Nat.lt_of_lt_of_le ht (tower_le_output (k := 5) (by decide))

private theorem twice_three_pow_le_two_pow (x : Nat) : 2 * 3 ^ x ≤ 2 ^ (2 * x + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (three_pow_le_two_pow x)

private theorem pow_add_two_le_pow_succ {x : Nat} (hx : 1 ≤ x) : 2 ^ x + 2 ≤ 2 ^ (x + 1) := by
  have h : 2 ≤ 2 ^ x := Nat.pow_le_pow_right (n := 2) (by decide) hx
  rw [Nat.pow_succ]
  omega

private theorem three_pow_closed_lt_tower {x y : Nat} (h : 2 * x + 2 < y) :
    3 ^ ((3 ^ (3 ^ x) - 1) / 2) < tower 2 3 y := by
  have h1 : 2 * 3 ^ x + 1 < tower 2 1 y := calc
    2 * 3 ^ x + 1 ≤ 2 ^ (2 * x + 1) + 2 := Nat.add_le_add (twice_three_pow_le_two_pow x) (by decide)
    _ ≤ 2 ^ (2 * x + 1 + 1) := pow_add_two_le_pow_succ (by omega)
    _ < tower 2 1 y := pow_lt_tower_succ (r := 0) h
  have h2 : 2 * 3 ^ (3 ^ x) < tower 2 2 y :=
    Nat.lt_of_le_of_lt (twice_three_pow_le_two_pow _) (pow_lt_tower_succ h1)
  have hquot : 2 * ((3 ^ (3 ^ x) - 1) / 2) ≤ 2 * 3 ^ (3 ^ x) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
  exact Nat.lt_of_le_of_lt (three_pow_le_two_pow _) (pow_lt_tower_succ (Nat.lt_of_le_of_lt hquot h2))

theorem tower_output_3_0_lt_output_six : Towers.output 3 0 < output 6 := by
  have h := three_pow_closed_lt_tower (by decide : 2 * 52 + 2 < a 8)
  rw [Towers.output_3_0]
  calc
    3 ^ ((3 ^ (3 ^ 52) - 1) / 2) < tower 2 3 (a 8) := h
    _ ≤ tower 2 5 (a 8) := tower_le_tower 3 2 (a 8)
    _ ≤ output 6 := tower_le_output (k := 6) (by decide)

private theorem g_le_pow (x : Nat) : Hyper.g x ≤ 2 ^ (x + 2) := calc
  Hyper.g x = 4 * (2 ^ x - 1) := Hyper.g_eq_pow x
  _ ≤ 4 * 2 ^ x := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
  _ = 2 ^ (x + 2) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _

-- Keep enough room for both the next multiplication and the additive term in the estimate for `g`.
private theorem g_scale_le_pow {e x z : Nat} (he : e ≤ 29) (hz : 2 ^ 32 * x + 2 ≤ z) :
    2 ^ 32 * Hyper.g (2 ^ e * x) + 2 ≤ 2 ^ z := by
  cases x with
  | zero =>
    have hz' : 1 ≤ z := Nat.le_trans (by decide : 1 ≤ 2 ^ 32 * 0 + 2) hz
    simpa only [Nat.mul_zero, Hyper.g_zero, Nat.zero_add] using
      Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hz'
  | succ x =>
    have hscale := Nat.mul_le_mul_right (x + 1) (Nat.pow_le_pow_right (n := 2) (by decide) he)
    have hroom : 32 + (2 ^ e * (x + 1) + 2) + 1 ≤ z := by omega
    calc
      2 ^ 32 * Hyper.g (2 ^ e * (x + 1)) + 2 ≤ 2 ^ 32 * 2 ^ (2 ^ e * (x + 1) + 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (g_le_pow _)) 2
      _ = 2 ^ (32 + (2 ^ e * (x + 1) + 2)) + 2 := by rw [Nat.pow_add 2 32 (2 ^ e * (x + 1) + 2)]
      _ ≤ 2 ^ (32 + (2 ^ e * (x + 1) + 2) + 1) := pow_add_two_le_pow_succ (by omega)
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) hroom

private theorem response_four_eq (y : Nat) : Hyper.response 4 y =
    Hyper.g (2 ^ 29 * Hyper.g (2 ^ 13 * Hyper.g (2 ^ 5 * Hyper.g (2 ^ 1 * Hyper.g (2 ^ 3 * y))))) := by
  have hdouble : 2 * (2 * (2 * y)) = 2 ^ 3 * y := by omega
  simp only [Hyper.response, ite_eq_right (by decide : ¬ (3 : Nat) = 0),
    ite_eq_right (by decide : ¬ (2 : Nat) = 0), ite_eq_right (by decide : ¬ (1 : Nat) = 0),
    ite_eq_left True.intro, hdouble, show Hyper.g 0 + 1 = 1 from rfl,
    show Hyper.g 1 + 1 = 5 from rfl, show Hyper.g 2 + 1 = 13 from rfl,
    show Hyper.g 3 + 1 = 29 from rfl]

private theorem response_four_le_tower {y z : Nat} (hz : 2 ^ 32 * y + 2 ≤ 2 ^ z) :
    Hyper.response 4 y ≤ tower 2 6 z := by
  rw [response_four_eq]
  have h1 := g_scale_le_pow (e := 3) (by decide) hz
  have h2 := g_scale_le_pow (e := 1) (by decide) h1
  have h3 := g_scale_le_pow (e := 5) (by decide) h2
  have h4 := g_scale_le_pow (e := 13) (by decide) h3
  have h5 := g_scale_le_pow (e := 29) (by decide) h4
  have unscale (x : Nat) : x ≤ 2 ^ 32 * x + 2 := by omega
  exact Nat.le_trans (unscale _) h5

theorem hyper_output20_lt_output_seven : Hyper.output20 < output 7 := by
  have h : 2 ^ 32 * Hyper.response 1 2 + 2 ≤ 2 ^ 60 := by decide
  calc
    Hyper.output20 ≤ tower 2 6 60 := response_four_le_tower (y := Hyper.response 1 2) (z := 60) h
    _ < tower 2 6 (a 9) := tower_strict_mono 6 (by decide : 60 < a 9)
    _ ≤ output 7 := tower_le_output (k := 7) (by decide)

private theorem mono_of_le_succ (u : Nat → Nat) (hs : ∀ i, u i ≤ u (i + 1))
    {i j : Nat} (h : i ≤ j) : u i ≤ u j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (hs _)

private theorem argument_le_argument_succ (k i : Nat) : argument k i ≤ argument k (i + 1) := by
  have h := Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self (n := argument k i) (by decide : 2 ≤ 2)))
    (pow_le_a (argument k i))
  dsimp only [argument]
  omega

private theorem two_pow_59_le_argument_one {k : Nat} (hk : 3 ≤ k) :
    2 ^ 59 ≤ argument k 1 := by
  have ha_mono : a 5 ≤ a (k + 2) := mono_of_le_succ a (fun i => by rw [a_succ]; omega)
    (Nat.add_le_add_right hk 2)
  let b := argument k 0
  have hb : 58 ≤ b := ha_mono
  have hf : 2 ^ b ≤ f b := by
    rw [f_eq_pow, Nat.pow_succ 2 b]
    have h : 2 ≤ 2 ^ b := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
    omega
  have hpow : 2 ^ 59 ≤ 2 ^ (b + 1) :=
    Nat.pow_le_pow_right (n := 2) (i := 59) (j := b + 1) (by decide) (by omega)
  change 2 ^ 59 ≤ a b + f b + 2 + k
  rw [Nat.pow_succ 2 b] at hpow
  have ha := pow_le_a b
  omega

private theorem ten_pow_le_output {k digits exponent : Nat} (hd : 4 * digits ≤ exponent)
    (harg : exponent ≤ argument k (k - 2)) : 10 ^ digits ≤ output k := calc
  10 ^ digits ≤ (2 ^ 4) ^ digits := Nat.pow_le_pow_left (by decide) _
  _ = 2 ^ (4 * digits) := (Nat.pow_mul 2 4 digits).symm
  _ ≤ 2 ^ argument k (k - 2) := Nat.pow_le_pow_right (by decide) (Nat.le_trans hd harg)
  _ ≤ output k := pow_le_a _

private theorem digits_from_sixteen {n digits : Nat} (hn : 16 ≤ n) (hd : 4 * digits ≤ 2 ^ 59) :
    IBBGe n ((10 : Int) ^ digits) := by
  let k := n - 13
  have hk : 3 ≤ k := by omega
  have hw := exact_witness (k - 2)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 15 = n by omega] at hw
  have harg : 2 ^ 59 ≤ argument k (k - 2) :=
    Nat.le_trans (two_pow_59_le_argument_one hk)
      (mono_of_le_succ (argument k) (argument_le_argument_succ k) (by omega))
  have hcast := Int.ofNat_le.mpr (ten_pow_le_output hd harg)
  rw [Int.natCast_pow] at hcast
  exact hw.toIBBGe_of_le hcast

/-- Every exact length from 16 has a witness with more than a million decimal digits. -/
theorem million_digits_from_sixteen {n : Nat} (hn : 16 ≤ n) : IBBGe n ((10 : Int) ^ 1000000) :=
  digits_from_sixteen (digits := 1000000) hn (by decide)

/-- Every exact length from 16 has a witness with more than `10^17` decimal digits. -/
theorem ten_pow_seventeen_digits_from_sixteen {n : Nat} (hn : 16 ≤ n) :
    IBBGe n ((10 : Int) ^ (10 ^ 17 : Nat)) :=
  digits_from_sixteen (digits := 10 ^ 17) hn (by decide)

end Promo.DriftRecords
