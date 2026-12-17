import Promo.UpperMultiDrift

namespace Promo.UpperMulti

open SmallUpper

private def scanLeft (stride : Nat) : Body :=
  List.replicate stride (.move (-1)) ++ [.staticCall 1]

/-- A scan moves left once per nonzero cell in the arithmetic progression. -/
private theorem scanLeft_call {main : Body} (stride distance : Nat) (t : Tape)
    (h : Int) (rest : Body)
    (hnz : ∀ i < distance, t (h - (stride * i : Nat)) ≠ 0)
    (hz : t (h - (stride * distance : Nat)) = 0) :
    Steps [main, scanLeft stride] ⟨t, h, .staticCall 1 :: rest⟩
      ⟨t, h - (stride * distance : Nat), rest⟩ := by
  induction distance generalizing h with
  | zero =>
    simpa using Steps.staticCall_skip_zero (procs := [main, scanLeft stride]) t h 1 rest
      (by simpa using hz)
  | succ distance ih =>
    have hhere : t h ≠ 0 := by simpa using hnz 0 (by omega)
    apply Steps.trans (Steps.staticCall_enter t h 1 _ rest hhere (by rfl))
    simp only [scanLeft, List.append_assoc, List.singleton_append]
    apply Steps.trans (Steps.move_lefts [main, scanLeft stride] stride t h (.staticCall 1 :: rest))
    have hadd (i : Nat) : h - (stride : Int) - (stride * i : Nat) =
        h - (stride * (i + 1) : Nat) := by
      rw [Nat.mul_succ, Int.natCast_add]
      omega
    simpa only [hadd] using ih (h - stride)
      (fun i hi => by rw [hadd]; exact hnz (i + 1) (by omega)) (by simpa only [hadd] using hz)

private def evenTrail (s : Int) (count : Nat) (origin : Int) : Tape :=
  fun a =>
    if a = 0 then origin
    else if a % 2 = 0 ∧ -(2 * (count : Int)) ≤ a ∧ a < 0 then -s
    else 0

private def signedNat (s : Int) (k : Nat) : Int :=
  if s = 1 then k else -(k : Int)

private theorem next_signedNat {s : Int} (hs : s = 1 ∨ s = -1) (k : Nat) :
    signedNat s k + s = signedNat s (k + 1) := by
  rcases hs with rfl | rfl <;> simp [signedNat] <;> omega

private theorem next_signedNat_ne_zero {s : Int} (hs : s = 1 ∨ s = -1) (k : Nat) :
    signedNat s (k + 1) ≠ 0 := by
  rcases hs with rfl | rfl <;> simp [signedNat] <;> omega

private theorem evenTrail_add_origin (s : Int) (count : Nat) (origin d : Int) :
    (evenTrail s count origin).add 0 d = evenTrail s count (origin + d) := by
  funext a
  by_cases ha : a = 0 <;> simp [Tape.add, evenTrail, ha]

private theorem evenTrail_add_left (s : Int) (count : Nat) (origin : Int) :
    (evenTrail s count origin).add (-(2 * (count + 1 : Int))) (-s) =
      evenTrail s (count + 1) origin := by
  funext a
  simp only [Tape.add, evenTrail, Int.natCast_succ]
  by_cases h0 : a = 0
  · subst a
    have hne : ¬ (0 : Int) = -(2 * ((count : Int) + 1)) := by omega
    simp [hne]
  · have hset :
      a = -(2 * ((count : Int) + 1)) →
      (¬(a % 2 = 0 ∧ -(2 * (count : Int)) ≤ a ∧ a < 0)) ∧
        (a % 2 = 0 ∧ -(2 * ((count : Int) + 1)) ≤ a ∧ a < 0) := by omega
    have hsame :
      a ≠ -(2 * ((count : Int) + 1)) →
      (a % 2 = 0 ∧ -(2 * (count : Int)) ≤ a ∧ a < 0 ↔
        a % 2 = 0 ∧ -(2 * ((count : Int) + 1)) ≤ a ∧ a < 0) := by omega
    by_cases h : a = -(2 * ((count : Int) + 1))
    · have hbefore := (hset h).1
      have hafter := (hset h).2
      simp only [ite_eq_right h0, ite_eq_left hafter, ite_eq_right hbefore, ite_eq_left h]
      omega
    · simp [h0, h, hsame h]

private theorem evenTrail_odd (s : Int) (count : Nat) (origin a : Int) (h : a % 2 = 1) :
    evenTrail s count origin a = 0 := by
  have hn : a ≠ 0 := by omega
  have hp : a % 2 ≠ 0 := by omega
  simp [evenTrail, hn, hp]

private theorem evenTrail_mark (s : Int) (count : Nat) (origin : Int)
    {i : Nat} (hi : 0 < i) (hic : i ≤ count) :
    evenTrail s count origin (-(2 * (i : Int))) = -s := by
  have h0 : -(2 * (i : Int)) ≠ 0 := by omega
  have hm : -(2 * (i : Int)) % 2 = 0 := by omega
  have hl : -(2 * (i : Int)) ≥ -(2 * (count : Int)) := by omega
  have hh : -(2 * (i : Int)) < 0 := by omega
  rw [evenTrail, ite_eq_right h0, ite_eq_left ⟨hm, hl, hh⟩]

private theorem evenTrail_nz {s origin : Int} (hs : s ≠ 0) (ho : origin ≠ 0)
    {count i : Nat} (hic : i ≤ count) :
    evenTrail s count origin (-(2 * (i : Int))) ≠ 0 := by
  cases i with
  | zero => simpa [evenTrail] using ho
  | succ i => rw [evenTrail_mark _ _ _ (by omega) hic]; omega

private def stepOverScan (s : Int) : Body :=
  [.add s, .staticCall 1, .add (-s), .move 1, .dynCall 1]

/-- A stride-two scan extends the nonzero streak when the entry starts at the origin.
An entry at a marker instead returns one position closer to the origin. -/
private theorem noHalt_stepOverScan {s : Int} (hs : s = 1 ∨ s = -1) :
    NoHalt [stepOverScan s, scanLeft 2] ⟨Tape.zero, 0, stepOverScan s⟩ := by
  let main := stepOverScan s
  let procs := [main, scanLeft 2]
  let I : Config → Prop := fun c =>
    ∃ (count round i : Nat) (rest : Body), i ≤ count ∧ (0 < count → 0 < round) ∧
      c = ⟨evenTrail s count (signedNat s round), -(2 * (i : Int)), main ++ rest⟩
  have hinit : I ⟨Tape.zero, 0, main⟩ := by
    refine ⟨0, 0, 0, [], by omega, by omega, ?_⟩
    have ht : evenTrail s 0 (signedNat s 0) = Tape.zero := by
      funext a
      by_cases ha : a = 0
      · simp [evenTrail, signedNat, Tape.zero, ha]
      · have hb : ¬ (a % 2 = 0 ∧ -(2 * ((0 : Nat) : Int)) ≤ a ∧ a < 0) := by omega
        simp only [evenTrail, Tape.zero, ite_eq_right ha, ite_eq_right hb]
    simp [ht]
  refine @noHalt_of_invariant procs I ?_ _ hinit
  intro c hc
  obtain ⟨count, round, i, rest, hic, hr, rfl⟩ := hc
  let t := evenTrail s count (signedNat s round)
  let r := [.add (-s), .move 1, .dynCall 1] ++ rest
  have hs0 : s ≠ 0 := by omega
  cases i with
  | zero =>
    let t' := evenTrail s count (signedNat s (round + 1))
    let l : Int := -(2 * (count + 1 : Int))
    have ht : t.add 0 s = t' := by
      simp only [t, t', evenTrail_add_origin, next_signedNat hs]
    have hbegin : Steps procs ⟨t, 0, main ++ rest⟩ ⟨t', 0, .staticCall 1 :: r⟩ := by
      rw [← ht]
      exact Steps.add_step t 0 s _
    have hz : t' l = 0 := by
      have hl0 : l ≠ 0 := by dsimp [l]; omega
      have hlb : ¬(l % 2 = 0 ∧ -(2 * (count : Int)) ≤ l ∧ l < 0) := by dsimp [l]; omega
      simp only [t', evenTrail, ite_eq_right hl0, ite_eq_right hlb]
    have hscan : Steps procs ⟨t', 0, .staticCall 1 :: r⟩ ⟨t', l, r⟩ := by
      have hrun := scanLeft_call (main := main) 2 (count + 1) t' 0 r
      simpa [l, procs] using hrun
        (fun j hj => by
          have hjc : j ≤ count := by omega
          simpa [t'] using evenTrail_nz hs0 (next_signedNat_ne_zero hs round) hjc)
        (by simpa [l] using hz)
    let t'' := evenTrail s (count + 1) (signedNat s (round + 1))
    have ht'' : t'.add l (-s) = t'' := evenTrail_add_left s count _
    have htail : Steps procs ⟨t', l, r⟩ ⟨t'', l + 1, .dynCall 1 :: rest⟩ := by
      rw [← ht'']
      exact (Steps.add_step t' l (-s) _).trans (Steps.move_step _ l 1 _)
    have horigin : t'' (l + 1) = 0 := evenTrail_odd _ _ _ _ (by dsimp [l]; omega)
    have htarget : l + 1 + (1 : Int) = -(2 * (count : Int)) := by dsimp [l]; omega
    have hguard : t'' (-(2 * (count : Int))) ≠ 0 :=
      evenTrail_nz hs0 (next_signedNat_ne_zero hs round) (by omega)
    obtain ⟨k, hk⟩ := (hbegin.trans hscan).trans htail
    have hlast : StepN procs 1 ⟨t'', l + 1, .dynCall 1 :: rest⟩
        ⟨t'', -(2 * (count : Int)), main ++ .schedMove 1 :: rest⟩ :=
      .single (by simp [step, horigin, hguard, htarget, procs, getProc?])
    exact ⟨k, _, hk.trans hlast, ⟨count + 1, round + 1, count, _, by omega, by omega, rfl⟩⟩
  | succ i =>
    let h : Int := -(2 * (i + 1 : Int))
    have hh : t h = -s := by
      simpa [h, t] using evenTrail_mark s count (signedNat s round) (i := i + 1) (by omega) hic
    have hzero : (t.add h s) h = 0 := by simp [hh]; omega
    have hhead : (t.add h s).add h (-s) = t := by
      rw [Tape.add_add_self, show s + -s = 0 by omega, Tape.add_zero_eq]
    have hbegin : Steps procs ⟨t, h, main ++ rest⟩ ⟨t.add h s, h, .staticCall 1 :: r⟩ :=
      Steps.add_step t h s _
    have hscan : Steps procs ⟨t.add h s, h, .staticCall 1 :: r⟩ ⟨t.add h s, h, r⟩ :=
      Steps.staticCall_skip_zero _ _ _ _ hzero
    have htail : Steps procs ⟨t.add h s, h, r⟩ ⟨t, h + 1, .dynCall 1 :: rest⟩ := by
      have hadd := Steps.add_step (procs := procs) (t.add h s) h (-s) (.move 1 :: .dynCall 1 :: rest)
      rw [hhead] at hadd
      exact hadd.trans (Steps.move_step _ h 1 _)
    have horigin : t (h + 1) = 0 := evenTrail_odd _ _ _ _ (by dsimp [h]; omega)
    have htarget : h + 1 + (1 : Int) = -(2 * (i : Int)) := by dsimp [h]; omega
    have hround : signedNat s round ≠ 0 := by
      have hpos := hr (by omega)
      cases round with
      | zero => omega
      | succ round => exact next_signedNat_ne_zero hs round
    have hguard : t (-(2 * (i : Int))) ≠ 0 :=
      evenTrail_nz hs0 hround (by omega)
    obtain ⟨k, hk⟩ := (hbegin.trans hscan).trans htail
    have hlast : StepN procs 1 ⟨t, h + 1, .dynCall 1 :: rest⟩
        ⟨t, -(2 * (i : Int)), main ++ .schedMove 1 :: rest⟩ :=
      .single (by simp [step, horigin, hguard, htarget, procs, getProc?])
    exact ⟨k, _, by simpa [h] using hk.trans hlast, ⟨count, round, i, _, by omega, hr, rfl⟩⟩

private def unitTrail (count gap round : Nat) : Tape :=
  fun a =>
    if a = 0 then -(round : Int)
    else if -(count : Int) ≤ a ∧ a < 0 ∧ a ≠ -(gap : Int) then 1
    else 0

private theorem unitTrail_origin (count gap round : Nat) :
    (unitTrail count gap round).add 0 (-1) = unitTrail count gap (round + 1) := by
  funext a
  by_cases ha : a = 0
  · subst a
    simp [Tape.add, unitTrail]
    omega
  · simp [Tape.add, unitTrail, ha]

private theorem unitTrail_gap (count gap round : Nat) (hg : 0 < gap) :
    unitTrail count gap round (-(gap : Int)) = 0 := by
  have h0 : -(gap : Int) ≠ 0 := by omega
  simp [unitTrail, h0]

private theorem unitTrail_mark (count gap round : Nat) {i : Nat}
    (hi : 0 < i) (hic : i ≤ count) (hg : i ≠ gap) :
    unitTrail count gap round (-(i : Int)) = 1 := by
  have h0 : -(i : Int) ≠ 0 := by omega
  have h : -(count : Int) ≤ -(i : Int) ∧ -(i : Int) < 0 ∧ -(i : Int) ≠ -(gap : Int) := by
    omega
  rw [unitTrail, ite_eq_right h0, ite_eq_left h]

private theorem unitTrail_zero_left (count gap round : Nat) :
    unitTrail count gap round (-(count + 1 : Int)) = 0 := by
  have h0 : -(count + 1 : Int) ≠ 0 := by omega
  have h : ¬ (-(count : Int) ≤ -(count + 1 : Int) ∧ -(count + 1 : Int) < 0 ∧
      -(count + 1 : Int) ≠ -(gap : Int)) := by omega
  rw [unitTrail, ite_eq_right h0, ite_eq_right h]

private theorem unitTrail_fill (count round : Nat) :
    (unitTrail count 1 round).add (-1) 1 =
      unitTrail (max count 1) (max count 1 + 1) round := by
  funext a
  by_cases h : a = -1
  · subst a
    have hg : unitTrail count 1 round (-1) = 0 := unitTrail_gap count 1 round (by omega)
    simp only [Tape.add_self, hg, Int.zero_add]
    exact (unitTrail_mark (max count 1) (max count 1 + 1) round
      (i := 1) (by omega) (by omega) (by omega)).symm
  · rw [Tape.add_other _ h]
    unfold unitTrail
    by_cases h0 : a = 0
    · simp [h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      have hp : (-(count : Int) ≤ a ∧ a < 0 ∧ a ≠ -(↑(1 : Nat) : Int)) ↔
          (-(↑(max count 1) : Int) ≤ a ∧ a < 0 ∧ a ≠ -(↑(max count 1 + 1) : Int)) := by omega
      simp only [hp]

private theorem unitTrail_shift (count round i : Nat) (hi : 0 < i) (hic : i ≤ count) :
    ((unitTrail count (i + 1) round).add (-(i : Int)) (-1)).add (-(i + 1 : Int)) 1 =
      unitTrail (max count (i + 1)) i round := by
  funext a
  by_cases h : a = -(i : Int)
  · subst a
    rw [Tape.add_other _ (by omega), Tape.add_self,
      unitTrail_mark count (i + 1) round hi hic (by omega), unitTrail_gap _ i _ hi]
    omega
  · by_cases h' : a = -(i + 1 : Int)
    · subst a
      rw [Tape.add_self, Tape.add_other _ (by omega)]
      have hg : unitTrail count (i + 1) round (-(i + 1 : Int)) = 0 := by
        simpa using unitTrail_gap count (i + 1) round (by omega)
      rw [hg]
      exact (unitTrail_mark (max count (i + 1)) i round (i := i + 1)
        (by omega) (by omega) (by omega)).symm
    · rw [Tape.add_other _ h', Tape.add_other _ h]
      unfold unitTrail
      by_cases h0 : a = 0
      · simp [h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        have hp : (-(count : Int) ≤ a ∧ a < 0 ∧ a ≠ -(↑(i + 1) : Int)) ↔
            (-(↑(max count (i + 1)) : Int) ≤ a ∧ a < 0 ∧ a ≠ -(i : Int)) := by omega
        simp only [hp]

private def stepThroughScan : Body :=
  [.add (-1), .move (-1), .add 1, .dynCall 1, .move 1, .dynCall 1]


private theorem scanLeft_entered {main : Body} (stride distance : Nat) (t : Tape)
    (h : Int) (rest : Body)
    (hnz : ∀ i < distance, t (h - (stride * (i + 1) : Nat)) ≠ 0)
    (hz : t (h - (stride * (distance + 1) : Nat)) = 0) :
    Steps [main, scanLeft stride] ⟨t, h, scanLeft stride ++ rest⟩
      ⟨t, h - (stride * (distance + 1) : Nat), rest⟩ := by
  simp only [scanLeft, List.append_assoc, List.singleton_append]
  apply Steps.trans (Steps.move_lefts [main, scanLeft stride] stride t h (.staticCall 1 :: rest))
  have heq (i : Nat) : h - (stride : Int) - (stride * i : Nat) =
      h - (stride * (i + 1) : Nat) := by
    rw [Nat.mul_succ, Int.natCast_add]
    omega
  simpa only [heq] using scanLeft_call (main := main) stride distance t (h - stride) rest
    (fun i hi => by rw [heq]; exact hnz i hi) (by rwa [heq])

private theorem returnThenRight {procs : List Body} (t : Tape) (h : Int) (rest : Body) :
    Steps procs ⟨t, h, .schedMove 1 :: .move 1 :: rest⟩ ⟨t, h, rest⟩ := by
  apply Steps.trans (Steps.schedMove_step t h 1 (.move 1 :: rest))
  have hs := Steps.move_step (procs := procs) t (h - 1) 1 rest
  simpa using hs

private theorem restart {main sub rest : Body} (t : Tape) (h : Int)
    (hzero : t h = 0) (hnz : t (h + 1) ≠ 0) :
    StepN [main, sub] 1 ⟨t, h, .dynCall 1 :: rest⟩
      ⟨t, h + 1, main ++ .schedMove 1 :: rest⟩ :=
  .single (by simp [step, hzero, hnz, getProc?])

/-- This main procedure shifts the unique zero cell right along its trail. When it reaches
the origin, the scan runs to the trail's left end to start a new traversal. -/
private theorem noHalt_stepThroughScan :
    NoHalt [stepThroughScan, scanLeft 1] ⟨Tape.zero, 0, stepThroughScan⟩ := by
  let main := stepThroughScan
  let procs := [main, scanLeft 1]
  let I : Config → Prop := fun c =>
    ∃ (count round i : Nat) (rest : Body), i ≤ count ∧ (0 < count → 0 < round) ∧
      c = ⟨unitTrail count (i + 1) round, -(i : Int), main ++ rest⟩
  have hinit : I ⟨Tape.zero, 0, main⟩ := by
    refine ⟨0, 0, 0, [], by omega, by omega, ?_⟩
    have ht : unitTrail 0 1 0 = Tape.zero := by
      funext a
      by_cases ha : a = 0
      · simp [unitTrail, Tape.zero, ha]
      · have hb : ¬ (-(↑(0 : Nat) : Int) ≤ a ∧ a < 0 ∧ a ≠ -(↑(1 : Nat) : Int)) := by omega
        simp only [unitTrail, Tape.zero, ite_eq_right ha, ite_eq_right hb]
    simp [ht]
  refine @noHalt_of_invariant procs I ?_ _ hinit
  intro c hc
  obtain ⟨count, round, i, rest, hic, hr, rfl⟩ := hc
  let r := [.move 1, .dynCall 1] ++ rest
  cases i with
  | zero =>
    let t := unitTrail count 1 round
    let mid := unitTrail count 1 (round + 1)
    let count' := max count 1
    let t' := unitTrail count' (count' + 1) (round + 1)
    have ht : (t.add 0 (-1)).add (-1) 1 = t' := by
      rw [show t.add 0 (-1) = mid from unitTrail_origin _ _ _, unitTrail_fill]
    have hprefix : Steps procs ⟨t, 0, main ++ rest⟩ ⟨t', -1, .dynCall 1 :: r⟩ := by
      rw [← ht]
      exact (Steps.add_step t 0 (-1) _).trans
        ((Steps.move_step _ 0 (-1) _).trans (Steps.add_step _ (-1) 1 _))
    have hselector : t' (-1) = 1 := by
      simpa using unitTrail_mark count' (count' + 1) (round + 1) (i := 1)
        (by omega) (by dsimp [count']; omega) (by dsimp [count']; omega)
    have hguard : t' 0 ≠ 0 := by simp [t', unitTrail]; omega
    have hcall : Steps procs ⟨t', -1, .dynCall 1 :: r⟩
        ⟨t', 0, scanLeft 1 ++ .schedMove 1 :: r⟩ := by
      exact Steps.dynCall_enter t' (-1) 1 1 _ r hselector hguard rfl
    let leftmost : Int := -(count' + 1 : Int)
    have hscan : Steps procs ⟨t', 0, scanLeft 1 ++ .schedMove 1 :: r⟩
        ⟨t', leftmost, .schedMove 1 :: r⟩ := by
      have hrun := scanLeft_entered (main := main) 1 count' t' 0 (.schedMove 1 :: r)
      simpa [leftmost, procs] using hrun
        (fun j hj => by
          have hm : t' (-(↑(j + 1) : Int)) = 1 :=
            unitTrail_mark count' (count' + 1) (round + 1) (by omega) (by omega) (by omega)
          rw [show (0 : Int) - (↑(1 * (j + 1)) : Int) = -(↑(j + 1) : Int) by simp, hm]
          decide)
        (by simpa using unitTrail_zero_left count' (count' + 1) (round + 1))
    have hreturn : Steps procs ⟨t', leftmost, .schedMove 1 :: r⟩
        ⟨t', leftmost, .dynCall 1 :: rest⟩ :=
      returnThenRight t' leftmost (.dynCall 1 :: rest)
    obtain ⟨k, hk⟩ := ((hprefix.trans hcall).trans hscan).trans hreturn
    have hz : t' leftmost = 0 := unitTrail_zero_left count' _ _
    have he : leftmost + (1 : Int) = -(count' : Int) := by dsimp [leftmost]; omega
    have hnz : t' (leftmost + 1) ≠ 0 := by
      have hm : t' (-(count' : Int)) = 1 :=
        unitTrail_mark count' (count' + 1) (round + 1) (i := count')
          (by dsimp [count']; omega) (by omega) (by omega)
      simp [he, hm]
    have hs' := hk.trans (restart t' leftmost hz hnz)
    rw [he] at hs'
    exact ⟨k, _, hs', ⟨count', round + 1, count', _, by omega, by omega, rfl⟩⟩
  | succ i =>
    let i' := i + 1
    let h : Int := -(i' : Int)
    let t := unitTrail count (i' + 1) round
    let count' := max count (i' + 1)
    let t' := unitTrail count' i' round
    have hhleft : h + (-1 : Int) = -(i' + 1 : Int) := by dsimp [h]; omega
    have ht : (t.add h (-1)).add (h + (-1 : Int)) 1 = t' := by
      rw [hhleft]
      exact unitTrail_shift count round i' (by dsimp [i']; omega) hic
    have hprefix : Steps procs ⟨t, h, main ++ rest⟩ ⟨t', h + (-1), .dynCall 1 :: r⟩ := by
      rw [← ht]
      exact (Steps.add_step t h (-1) _).trans
        ((Steps.move_step _ h (-1) _).trans (Steps.add_step _ _ 1 _))
    have hz : t' h = 0 := unitTrail_gap count' i' round (by dsimp [i']; omega)
    have hcancel : h + (-1 : Int) + 1 = h := by omega
    have hskip : Steps procs ⟨t', h + (-1), .dynCall 1 :: r⟩
        ⟨t', h, .schedMove 1 :: r⟩ := by
      simpa only [Int.natCast_one, hcancel] using
        Steps.dynCall_skip_zero (procs := procs) t' (h + (-1)) 1 r
          (by simpa only [Int.natCast_one, hcancel] using hz)
    have hreturn : Steps procs ⟨t', h, .schedMove 1 :: r⟩ ⟨t', h, .dynCall 1 :: rest⟩ :=
      returnThenRight t' h (.dynCall 1 :: rest)
    obtain ⟨k, hk⟩ := (hprefix.trans hskip).trans hreturn
    have he : h + (1 : Int) = -(i : Int) := by dsimp [h, i']; omega
    have hnz : t' (h + 1) ≠ 0 := by
      rw [he]
      cases i with
      | zero =>
        have hround := hr (by omega)
        have hzero : t' 0 = -(round : Int) := by simp [t', unitTrail]
        simpa only [Int.natCast_zero, Int.neg_zero, hzero] using
          (show -(round : Int) ≠ 0 by omega)
      | succ i =>
        have hm : t' (-(↑(i + 1) : Int)) = 1 :=
          unitTrail_mark count' i' round (i := i + 1) (by omega) (by dsimp [count', i']; omega)
            (by dsimp [i']; omega)
        rw [hm]
        decide
    have hs := hk.trans (restart t' h hz hnz)
    rw [he] at hs
    exact ⟨k, _, hs, ⟨count', round, i, _, by dsimp [count', i']; omega,
      fun _ => hr (by omega), rfl⟩⟩

/-- Check the three short programs with growing leftward scan trails. -/
def checkTrail (procs : List Body) : Bool :=
  decide (procs = [stepOverScan 1, scanLeft 2] ∨ procs = [stepOverScan (-1), scanLeft 2] ∨
    procs = [stepThroughScan, scanLeft 1])

theorem checkTrail_sound {procs : List Body} {out : Int}
    (h : checkTrail procs = true) (hh : ZeroHaltsWith procs out) : False := by
  have he := of_decide_eq_true h
  rcases he with rfl | rfl | rfl
  · obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
    exact noHalt_stepOverScan (Or.inl rfl) hn hp
  · obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
    exact noHalt_stepOverScan (Or.inr rfl) hn hp
  · obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
    exact noHalt_stepThroughScan hn hp


end Promo.UpperMulti
