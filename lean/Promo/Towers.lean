import Promo.Cascade

/-!
# Power towers in iPromo

The prefix `>+<@` arranges for the remaining instructions of main to run twice,
with a scheduled move left in between. The second procedure is the multiplier
from `Promo.Cascade`. Every extra copy of `<+@` in main raises the base to the
current result twice, once in each invocation.
-/

namespace Promo.Towers

open Steps Cascade

/-- Apply `x ↦ m^x` exactly `r` times. -/
def tower (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | r + 1, x => tower m r (m ^ x)

/-- Value of the first `@@` when the initial pair of cells is `m, m`. -/
def seed (m : Nat) := m ^ ((m + 1) * geom m m)

/-- The output of `source m r` at length `16 + m + 3*r`. -/
def output (m r : Nat) :=
  tower m r (m ^ geom m (tower m r (seed m)))

theorem output_closed {m : Nat} (hm : 1 < m) (r : Nat) :
    output m r = tower m r (m ^ ((m ^ tower m r (seed m) - 1) / (m - 1))) := by
  rw [output, geom_closed hm]

-- Derive the closed forms before substituting the large exponents.
private theorem seed_eq {m e : Nat} (h : (m + 1) * geom m m = e) : seed m = m ^ e :=
  congrArg (m ^ ·) h

private theorem seed_two : seed 2 = 512 := rfl
private theorem seed_three : seed 3 = 3 ^ 52 := seed_eq (m := 3) (e := 52) rfl
private theorem seed_four : seed 4 = 4 ^ 425 := seed_eq (m := 4) (e := 425) rfl

private theorem output_zero {m x e : Nat} (hs : seed m = x) (hg : geom m x = e) :
    output m 0 = m ^ e := by
  rw [output, tower, tower, hs, hg]

private theorem output_one {m x e : Nat} (hs : seed m = x) (hg : geom m (m ^ x) = e) :
    output m 1 = m ^ (m ^ e) := by
  simp only [output, tower, hs, hg]

private theorem output_zero_two (x : Nat) (hs : seed 2 = x) :
    output 2 0 = 2 ^ (2 ^ x - 1) :=
  output_zero hs (geom_two x)

private theorem output_one_two (x : Nat) (hs : seed 2 = x) :
    output 2 1 = 2 ^ (2 ^ (2 ^ (2 ^ x) - 1)) :=
  output_one hs (geom_two (2 ^ x))

private theorem output_zero_closed (m : Nat) (hm : 1 < m) (x d : Nat) (hs : seed m = x)
    (hd : m - 1 = d) : output m 0 = m ^ ((m ^ x - 1) / d) := by
  subst d
  exact output_zero hs (geom_closed hm x)

private theorem output_one_closed (m : Nat) (hm : 1 < m) (x d : Nat) (hs : seed m = x)
    (hd : m - 1 = d) : output m 1 = m ^ (m ^ ((m ^ (m ^ x) - 1) / d)) := by
  subst d
  exact output_one hs (geom_closed hm (m ^ x))

theorem output_2_0 : output 2 0 = 2 ^ (2 ^ 512 - 1) := output_zero_two 512 seed_two

theorem output_3_0 : output 3 0 = 3 ^ ((3 ^ (3 ^ 52) - 1) / 2) := by
  have h := output_zero_closed 3 (by decide) (3 ^ 52) 2 seed_three rfl
  exact h

theorem output_4_0 : output 4 0 = 4 ^ ((4 ^ (4 ^ 425) - 1) / 3) := by
  have h := output_zero_closed 4 (by decide) (4 ^ 425) 3 seed_four rfl
  exact h

theorem output_2_1 : output 2 1 = 2 ^ (2 ^ (2 ^ (2 ^ 512) - 1)) := output_one_two 512 seed_two

theorem output_3_1 : output 3 1 = 3 ^ (3 ^ ((3 ^ (3 ^ (3 ^ 52)) - 1) / 2)) := by
  have h := output_one_closed 3 (by decide) (3 ^ 52) 2 seed_three rfl
  exact h

private def start : Body := [.move 1, .add 1, .move (-1), .dynCall 1]

private def lifts : Nat → Body
  | 0 => []
  | r + 1 => .move (-1) :: .add 1 :: .dynCall 1 :: lifts r

private def stage (r : Nat) : Body :=
  .add 1 :: .move (-1) :: .add 1 :: .dynCall 2 :: lifts r

/-- The outer `@` calls main on cell 1. The inner `@` calls procedure 1 on cell 2.
    Both cells now hold `m`, and the head is on cell 1. -/
private theorem setup (m : Nat) (s : Body) :
    ∃ t, Steps [start ++ s, body m] ⟨Tape.zero, 0, start ++ s⟩
      ⟨t, 1, s ++ .schedMove 1 :: s⟩ ∧ Cells t 2 [m, m] ∧ t 3 = 0 := by
  let procs := [start ++ s, body m]
  let a := Tape.zero.add 1 1
  let b := a.add 2 1
  have hb : Cells b 2 [1, 1] := by
    refine ⟨by simp [b, a, Tape.zero], by simp [b, a, Tape.zero], ?_⟩
    intro j hj
    simp [b, a, Tape.zero, show j ≠ 2 by omega, show j ≠ 1 by omega]
  have hp : getProc? procs 1 = some (body m) := rfl
  obtain ⟨t, hs, ht, hr⟩ := dynamic hp hb 1 (by simp [b, a, Tape.zero]) (s ++ .schedMove 1 :: s)
  refine ⟨t, ?_, ?_, by rw [hr 3 (by decide)]; simp [b, a, Tape.zero]⟩
  · simp only [start, List.cons_append, List.nil_append]
    apply Steps.trans (move_step _ 0 1 _)
    apply Steps.trans (add_step _ 1 1 _)
    apply Steps.trans (move_step _ 1 (-1) _)
    apply Steps.trans (dynCall_enter a 0 1 0 (start ++ s) s
      (by simp [a, Tape.zero]) (by simp [a, Tape.zero]) rfl)
    simp only [start, List.cons_append, List.nil_append]
    apply Steps.trans (move_step a 1 1 _)
    apply Steps.trans (add_step a 2 1 _)
    apply Steps.trans (move_step b 2 (-1) _)
    exact hs
  · simpa [cascade, geom] using ht

private theorem pad {t : Tape} {h : Int} {x : Nat} (a : Cells t h [x]) :
    Cells t h [x, 0] := by
  refine ⟨a.1, a.2 _ (by omega), ?_⟩
  exact fun j hj => a.2 j (by omega)

/-- `+<+` starting one place left of `x` prepares the selector for `@@`. -/
private theorem prepare {t : Tape} {h : Int} {x y : Nat} (a : Cells t h [x, y]) :
    Cells ((t.add (h - 1) 1).add (h - 2) 1) h [x, y + 1, 1] := by
  obtain ⟨hx, hy, hz⟩ := a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Tape.add_other _ (by omega), Tape.add_other _ (by omega), hx]
  · rw [Tape.add_other _ (by omega), Tape.add_self, hy]
    simp
  · rw [show h - 1 - 1 = h - 2 by omega, Tape.add_self, Tape.add_other _ (by omega),
        hz _ (by omega)]
    rfl
  · intro j hj
    rw [Tape.add_other _ (by omega), Tape.add_other _ (by omega), hz _ (by omega)]

/-- Each `<+@` writes 1 on a fresh cell and calls the multiplier on the old one.
    This replaces the 1 by `m^x` and returns to it. -/
private theorem run_lifts {procs : List Body} {m : Nat} (hp : getProc? procs 1 = some (body m))
    (r : Nat) {t : Tape} {h : Int} {x : Nat} (a : Cells t h [x]) (rest : Body) :
    ∃ u, Steps procs ⟨t, h, lifts r ++ rest⟩ ⟨u, h - r, rest⟩ ∧
      Cells u (h - r) [tower m r x] := by
  induction r generalizing t h x with
  | zero =>
    simp only [lifts, List.nil_append, Int.natCast_zero, Int.sub_zero, tower]
    exact ⟨t, Steps.refl _ _, a⟩
  | succ r ih =>
    let t' := t.add (h - 1) 1
    have sel : t' (h - 1) = 1 := by simp [t', a.2 _ (Int.le_refl _)]
    have live : Cells t' h [x, 1] := by
      unfold t'
      exact ⟨by rw [Tape.add_other _ (by omega), a.1], sel,
        (pad a).2.2.add_right (show h - 1 - 1 < h - 1 by omega) 1⟩
    obtain ⟨u, hu, cells, _⟩ := dynamic hp live 1 sel (lifts r ++ rest)
    rw [cascade_one] at cells
    simp only [cascade, Nat.one_mul] at cells
    obtain ⟨v, hv, result⟩ := ih cells.2
    rw [show h - ((r + 1 : Nat) : Int) = h - 1 - r by omega, tower]
    refine ⟨v, ?_, result⟩
    simp only [lifts, List.cons_append]
    apply Steps.trans (move_step t h (-1) _)
    rw [show h + (-1) = h - 1 by omega]
    apply Steps.trans (add_step t (h - 1) 1 _)
    exact hu.trans hv

private theorem run_stage {procs : List Body} {m : Nat} (hp : getProc? procs 1 = some (body m))
    (r : Nat) {t : Tape} {h : Int} {x y : Nat} (a : Cells t h [x, y]) (rest : Body) :
    ∃ u, Steps procs ⟨t, h - 1, stage r ++ rest⟩ ⟨u, h - 2 - r, rest⟩ ∧
      Cells u (h - 2 - r) [tower m r (m ^ ((y + 1) * geom m x))] := by
  obtain ⟨v, hv, av⟩ := double_call hp (prepare a) (lifts r ++ rest)
  obtain ⟨u, hu, au⟩ := run_lifts hp r av rest
  refine ⟨u, ?_, au⟩
  simp only [stage, List.cons_append]
  apply Steps.trans (add_step t (h - 1) 1 _)
  apply Steps.trans (move_step _ (h - 1) (-1) _)
  rw [show h - 1 + (-1) = h - 2 by omega]
  apply Steps.trans (add_step _ (h - 2) 1 _)
  exact hv.trans hu

private theorem run (m r : Nat) :
    let main := start ++ stage r
    ∃ c, Steps [main, body m] ⟨Tape.zero, 0, main⟩ c ∧
      c.pending = [] ∧ c.tape c.head = (output m r : Int) := by
  intro main
  have hp : getProc? [main, body m] 1 = some (body m) := rfl
  obtain ⟨t, ht, at₁, _⟩ := setup m (stage r)
  obtain ⟨u, hu, au⟩ := run_stage hp r at₁ (.schedMove 1 :: stage r)
  obtain ⟨v, hv, av⟩ := run_stage hp r (pad au) []
  rw [List.append_nil] at hv
  refine ⟨_, ht.trans (hu.trans ((schedMove_step u _ 1 _).trans hv)), rfl, ?_⟩
  simpa only [output, seed, Nat.zero_add, Nat.one_mul] using av.1

/-- Short variant. The inner `@@` sees a zero at address 3, so only the outer
    one applies the three-cell rule. -/
theorem short : HaltsWith ">+<@+@@+--#<#>+++" 0 (3 ^ 52) := by
  let s : Body := [.add 1, .dynCall 2]
  let procs := [start ++ s, body 3]
  have hp : getProc? procs 1 = some (body 3) := rfl
  obtain ⟨t, ht, a, h3⟩ := setup 3 s
  obtain ⟨u, hu, au⟩ := double_call hp (prepare a) []
  refine ⟨⟨u, 0, []⟩, ?_, rfl, au.1⟩
  apply Steps.trans ht
  apply Steps.trans (add_step t 1 1 _)
  let t' := t.add 1 1
  apply Steps.trans (dynCall_skip_zero t' 1 2 _ (by change t' 3 = 0; simp [t', h3]))
  apply Steps.trans (schedMove_step t' 3 2 _)
  apply Steps.trans (schedMove_step t' 1 1 _)
  apply Steps.trans (add_step t' 0 1 _)
  exact hu

/-! ## Source, decoding and exact length -/

private def liftSymbols : Nat → List Symbol
  | 0 => []
  | r + 1 => .left :: .plus :: .atSign :: liftSymbols r

private def mainSymbols (r : Nat) : List Symbol :=
  [.right, .plus, .left, .atSign, .plus, .left, .plus, .atSign, .atSign] ++ liftSymbols r

private def bodySymbols (m : Nat) : List Symbol :=
  [.minus, .hash, .left, .hash, .right] ++ List.replicate m .plus

/-- `>+<@+<+@@` then `r` copies of `<+@`, then `+--#<#>` and `m` pluses. -/
def source (m r : Nat) : String :=
  renderSymbols (mainSymbols r ++ [.plus, .minus] ++ bodySymbols m)

private theorem split (m r : Nat) :
    splitBodies (mainSymbols r ++ [.plus, .minus] ++ bodySymbols m) =
      [mainSymbols r, bodySymbols m] := by
  have pluses : splitBodies (List.replicate m .plus) = [List.replicate m .plus] := by
    induction m with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.replicate_succ, splitBodies] at ih ⊢
        rw [ih]
  have tail : splitBodies (liftSymbols r ++ (.plus :: .minus :: bodySymbols m)) =
      [liftSymbols r, bodySymbols m] := by
    induction r with
    | zero => simp [liftSymbols, bodySymbols, splitBodies, pluses]
    | succ r ih => simp [liftSymbols, splitBodies, ih]
  simp [mainSymbols, splitBodies, tail]

private theorem parseMain (r : Nat) : parseBody (mainSymbols r) = start ++ stage r := by
  have aux : ∀ k, parseBody (liftSymbols k) = lifts k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change parseBody (liftSymbols (k + 1)) = .move (-1) :: .add 1 :: .dynCall 1 :: lifts k
      rw [← ih]
      cases k <;> rfl
  unfold stage
  rw [← aux]
  cases r <;> rfl

private theorem parseMult (m : Nat) : parseBody (bodySymbols m) = body m := by
  have aux : parseBody (List.replicate m Symbol.plus) = List.replicate m (.add 1) := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  unfold body
  rw [← aux]
  rfl

theorem length (m r : Nat) : progLen (source m r) = 16 + m + 3 * r := by
  have aux : (liftSymbols r).length = 3 * r := by
    induction r with
    | zero => rfl
    | succ r ih => simp [liftSymbols, ih, Nat.mul_succ]
  simp [progLen, source, filterSymbols_renderSymbols, mainSymbols, bodySymbols, aux]
  omega

theorem halts (m r : Nat) : HaltsWith (source m r) 0 (output m r : Int) := by
  unfold HaltsWith decode source decodeSymbols
  rw [filterSymbols_renderSymbols, split]
  simp only [List.map_cons, List.map_nil, parseMain, parseMult]
  exact run m r

/-- Two more exponentiations for each three extra source symbols. -/
theorem exact_witness (m r : Nat) : ExactWitness (16 + m + 3 * r) (output m r : Int) := by
  refine ⟨source m r, ?_, length m r, halts m r⟩
  unfold isIPromo decode source
  rw [filterSymbols_renderSymbols]
  rfl

theorem tower_ge {m : Nat} (hm : 2 ≤ m) (r x : Nat) : x ≤ tower m r x := by
  induction r generalizing x with
  | zero => exact Nat.le_refl _
  | succ r ih => exact Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hm)) (ih (m ^ x))

/-- The smallest member with base at least two already beats the former length-21
    witness, regardless of how many extra copies of `<+@` are used. -/
theorem output_ge {m : Nat} (hm : 2 ≤ m) (r : Nat) :
    2 ^ (2 ^ 512 - 1) ≤ output m r := by
  have pos : 0 < m := by omega
  have base : 512 ≤ seed m := by
    change 2 ^ ((2 + 1) * geom 2 2) ≤ m ^ ((m + 1) * geom m m)
    exact Nat.le_trans (Nat.pow_le_pow_left hm _)
      (Nat.pow_le_pow_right pos
        (Nat.mul_le_mul (Nat.add_le_add_right hm 1) (geom_mono hm hm)))
  have exp : 2 ^ 512 - 1 ≤ geom m (tower m r (seed m)) := by
    exact Nat.le_trans (Nat.le_of_eq (geom_two 512).symm)
      (geom_mono hm (Nat.le_trans base (tower_ge hm r _)))
  calc
    2 ^ (2 ^ 512 - 1) ≤ m ^ (2 ^ 512 - 1) := Nat.pow_le_pow_left hm _
    _ ≤ m ^ geom m (tower m r (seed m)) := Nat.pow_le_pow_right pos exp
    _ ≤ output m r := tower_ge hm r _

theorem two_pow_256_lt_output {m : Nat} (hm : 2 ≤ m) (r : Nat) :
    2 ^ 256 < output m r := by
  apply Nat.lt_of_lt_of_le _ (output_ge hm r)
  apply Nat.pow_lt_pow_right (by decide)
  apply Nat.le_sub_of_add_le
  have pow_le := Nat.pow_le_pow_right (n := 2) (by decide) (show 9 ≤ 512 by decide)
  exact Nat.le_trans (show 258 ≤ 2 ^ 9 by decide)
    pow_le

/-- In particular, a witness with more than a million decimal digits exists at
    every exact length from 18 onwards. -/
theorem million_digits {n : Nat} (hn : 18 ≤ n) : IBBGe n (10 ^ 1000000) := by
  let m := n - 16
  have w : ExactWitness n (output m 0 : Int) := by
    have len : 16 + m + 3 * 0 = n := by omega
    exact len ▸ exact_witness m 0
  apply w.toIBBGe_of_le
  have bound (digits : Nat) (exp : 4 * digits ≤ 2 ^ 512 - 1) :
      10 ^ digits ≤ output m 0 := calc
    10 ^ digits ≤ (2 ^ 4) ^ digits := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (4 * digits) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2 ^ (2 ^ 512 - 1) := Nat.pow_le_pow_right (by decide) exp
    _ ≤ output m 0 := output_ge (by omega) _
  have cast (d : Nat) (e : 4 * d ≤ 2 ^ 512 - 1) : (10 : Int) ^ d ≤ output m 0 := by
    have h := Int.ofNat_le.mpr (bound d e)
    rw [Int.natCast_pow] at h
    exact h
  apply cast 1000000
  apply Nat.le_sub_of_add_le
  have pow_le := Nat.pow_le_pow_right (n := 2) (by decide) (show 22 ≤ 512 by decide)
  exact Nat.le_trans (show 4 * 1000000 + 1 ≤ 2 ^ 22 by decide)
    pow_le

end Promo.Towers
