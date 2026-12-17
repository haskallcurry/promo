import Promo.Hyper
import Promo.Towers

namespace Promo.Hyper

open Towers (tower tower_ge)

private theorem pow_mono {a b : Nat} (h : a ≤ b) : (2 : Nat) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem le_pow (a : Nat) : a ≤ (2 : Nat) ^ a :=
  Nat.le_of_lt (Nat.lt_pow_self (by decide))

private theorem twice_le_pow {a : Nat} (h : 2 ≤ a) : 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha : 2 ≤ a
    · rw [Nat.two_pow_succ]
      have hprev := ih ha
      omega
    · have ha' : a = 1 := by omega
      subst a
      decide

private theorem tower_exp (r x : Nat) : tower 2 (r + 1) x = 2 ^ tower 2 r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => exact ih (2 ^ x)

private theorem tower_add (r s x : Nat) : tower 2 (r + s) x = tower 2 s (tower 2 r x) := by
  induction r generalizing x with
  | zero => rw [Nat.zero_add, tower]
  | succ r ih => simpa only [Nat.succ_add, tower] using ih (2 ^ x)

private theorem tower_base_mono (r : Nat) {a b : Nat} (h : a ≤ b) : tower 2 r a ≤ tower 2 r b := by
  induction r generalizing a b with
  | zero => exact h
  | succ r ih => exact ih (pow_mono h)

private theorem tower_height_mono {r s : Nat} (h : r ≤ s) (x : Nat) :
    tower 2 r x ≤ tower 2 s x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tower_add]
  exact tower_ge (by decide) k _

private theorem tower_two (m : Nat) : tower 2 2 m = 2 ^ (2 ^ m) := rfl

private theorem g_add_one_le_tower_two {x m : Nat} (hm : 2 ≤ m) (hx : x ≤ m) :
    g x + 1 ≤ tower 2 2 m := by
  have hpos : 0 < (2 : Nat) ^ x := Nat.two_pow_pos x
  have hExp : x + 2 ≤ (2 : Nat) ^ m := Nat.le_trans (by omega) (twice_le_pow hm)
  calc
    g x + 1 = 4 * (2 ^ x - 1) + 1 := by rw [g_eq_pow]
    _ ≤ 4 * 2 ^ x := by omega
    _ = 2 ^ (x + 2) := by rw [Nat.pow_add, Nat.mul_comm]
    _ ≤ 2 ^ (2 ^ m) := pow_mono hExp
    _ = tower 2 2 m := (tower_two m).symm

private theorem mul_le_tower_two {a b m : Nat} (hm : 2 ≤ m) (ha : a ≤ m) (hb : b ≤ m) :
    a * b ≤ tower 2 2 m := calc
  a * b ≤ m * m := Nat.mul_le_mul ha hb
  _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul (le_pow m) (le_pow m)
  _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
  _ ≤ 2 ^ (2 ^ m) := pow_mono (twice_le_pow hm)
  _ = tower 2 2 m := (tower_two m).symm

/-- Each level of the response recursion costs at most eight exponentiations
    when the seed bounds both arguments. -/
theorem response_le_tower (x : Nat) {y m : Nat} (hm : 2 ≤ m) (hx : x ≤ m) (hy : y ≤ m) :
    response x y ≤ tower 2 (8 * x) m := by
  induction x generalizing y m with
  | zero => simpa only [response, Nat.mul_zero, tower] using hy
  | succ k ih =>
    let m' := tower 2 2 m
    let w := tower 2 (8 * k + 4) m
    let y' := if k = 0 then g y else 2 * y
    have hkm : k ≤ m := Nat.le_trans (Nat.le_succ k) hx
    have hmm' : m ≤ m' := tower_ge (by decide) 2 m
    have hy' : y' ≤ m' := by
      dsimp only [y']
      split
      · exact Nat.le_trans (Nat.le_succ _) (g_add_one_le_tower_two hm hy)
      · have hdouble : 2 * y ≤ 2 ^ m :=
          Nat.le_trans (Nat.mul_le_mul_left 2 hy) (twice_le_pow hm)
        rw [show m' = 2 ^ (2 ^ m) from tower_two m]
        exact Nat.le_trans hdouble (le_pow (2 ^ m))
    have hrec : response k y' ≤ w := calc
      response k y' ≤ tower 2 (8 * k) m' :=
        ih (Nat.le_trans hm hmm') (Nat.le_trans hkm hmm') hy'
      _ = tower 2 (2 + 8 * k) m := (tower_add 2 (8 * k) m).symm
      _ ≤ w := tower_height_mono (by omega) m
    have hfactor : 2 ^ (g k + 1) ≤ w := calc
      2 ^ (g k + 1) ≤ 2 ^ tower 2 2 m := pow_mono (g_add_one_le_tower_two hm hkm)
      _ = tower 2 3 m := (tower_exp 2 m).symm
      _ ≤ w := tower_height_mono (by omega) m
    have hw : 2 ≤ w := Nat.le_trans hm (tower_ge (by decide) (8 * k + 4) m)
    have hmul := mul_le_tower_two hw hfactor hrec
    have hw' : 2 ≤ tower 2 2 w := Nat.le_trans hw (tower_ge (by decide) 2 w)
    have height : 8 * (k + 1) = ((8 * k + 4) + 2) + 2 := by omega
    calc
      response (k + 1) y = g (2 ^ (g k + 1) * response k y') := rfl
      _ ≤ tower 2 2 (tower 2 2 w) :=
        Nat.le_trans (Nat.le_succ _) (g_add_one_le_tower_two hw' hmul)
      _ = tower 2 (8 * (k + 1)) m := by
        rw [height, tower_add ((8 * k + 4) + 2) 2 m, tower_add (8 * k + 4) 2 m]

private theorem extend_upper {x y r m : Nat} (hm : 2 ≤ m) (hx : x ≤ m)
    (hy : y ≤ tower 2 r m) : response x y ≤ tower 2 (r + 8 * x) m := by
  rw [tower_add r (8 * x) m]
  have hbase := tower_ge (by decide : 2 ≤ 2) r m
  exact response_le_tower x (Nat.le_trans hm hbase) (Nat.le_trans hx hbase) hy

private def argumentBound : Nat := 2 ^ 126

private theorem small_le_argumentBound {n : Nat} (hn : n ≤ 128) : n ≤ argumentBound :=
  Nat.le_trans hn (pow_mono (by decide : 7 ≤ 126))

private theorem finish_at_26 {r z : Nat} (hz : z ≤ tower 2 r argumentBound)
    (height : 2 + r ≤ 2 ^ 131) : z ≤ tower 2 (2 ^ 131) 26 := by
  have h126 : 126 ≤ (2 : Nat) ^ 26 :=
    Nat.le_trans (by decide : 126 ≤ 128) (pow_mono (by decide : 7 ≤ 26))
  have hseed : argumentBound ≤ tower 2 2 26 :=
    Nat.le_trans (pow_mono h126) (Nat.le_of_eq (tower_two 26).symm)
  calc
    z ≤ tower 2 r argumentBound := hz
    _ ≤ tower 2 r (tower 2 2 26) := tower_base_mono r hseed
    _ = tower 2 (2 + r) 26 := (tower_add 2 r 26).symm
    _ ≤ tower 2 (2 ^ 131) 26 := tower_height_mono height 26

/-- The length-21 record output lies below the indicated tower from seed 26. -/
theorem output21_le_tower : output21 ≤ tower 2 (2 ^ 131) 26 := by
  have hm := small_le_argumentBound (by decide : 2 ≤ 128)
  have h4 := extend_upper (x := 4) (r := 0) hm (small_le_argumentBound (by decide)) hm
  have h60 := extend_upper (x := 60) hm (small_le_argumentBound (by decide)) h4
  have height : 2 + (0 + 8 * 4 + 8 * 60) ≤ (2 : Nat) ^ 131 :=
    Nat.le_trans (by decide : 2 + (0 + 8 * 4 + 8 * 60) ≤ 2 ^ 10)
      (pow_mono (by decide : 10 ≤ 131))
  exact finish_at_26 h60 height

/-- The length-22 record output lies below the indicated tower from seed 26. -/
theorem output22_le_tower : output22 ≤ tower 2 (2 ^ 131) 26 := by
  have hm := small_le_argumentBound (by decide : 2 ≤ 128)
  have h1 := extend_upper (x := 1) (r := 0) hm (small_le_argumentBound (by decide)) hm
  have h5 := extend_upper (x := 5) hm (small_le_argumentBound (by decide)) h1
  have h124 := extend_upper (x := 124) hm (small_le_argumentBound (by decide)) h5
  have hlast := extend_upper (x := argumentBound - 3) hm (Nat.sub_le _ _) h124
  have hbudget (m : Nat) (h : 128 ≤ m) :
      2 + (0 + 8 * 1 + 8 * 5 + 8 * 124 + 8 * (m - 3)) ≤ m * 32 := by omega
  have height : 2 + (0 + 8 * 1 + 8 * 5 + 8 * 124 + 8 * (argumentBound - 3)) ≤ 2 ^ 131 := by
    rw [show (131 : Nat) = 126 + 5 from rfl, Nat.pow_add]
    exact hbudget argumentBound (small_le_argumentBound (by decide))
  exact finish_at_26 hlast height

end Promo.Hyper
