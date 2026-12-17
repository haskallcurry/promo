import Promo.DriftRecords

/-!
# iPromo witnesses with nested reentry

The main body consists of `#`, a run of pluses, one or more copies of
`<@>`, and `#<`. The secondary procedure is `-<@+>#++`. On blank tape
each dynamic call produces a large value with blank cells on its left.
The final static call uses that value as the depth of another recursion.
-/

namespace Promo.NestedRecords

open Steps
open DriftRecords (a f a_pos selector_ge_two)
open DriftRecords.Dispatch

/-- Value at the end of main reentered on head value `i + 1` with blank cells to its left. -/
def argument (k : Nat) : Nat → Nat
  | 0 => a (k + 2) + f (k + 2)
  | i + 1 =>
    let b := argument k i
    a b + f b + 2 + k

private def iterateHeight (k : Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | count + 1 => iterateHeight k (argument k (x - 1)) count

/-- Value passed to the final recursive call after `count` copies of `<@>`. -/
def heightIter (k count : Nat) : Nat := iterateHeight k k count

def height (k : Nat) : Nat := heightIter k 1

def heightTwice (k : Nat) : Nat := heightIter k 2

/-- Exact output of the witness with `k ≥ 1` pluses and `count ≥ 1` copies of `<@>`. -/
noncomputable def outputIter (k count : Nat) : Nat := a (argument k (heightIter k count - 2))

noncomputable def output (k : Nat) : Nat := outputIter k 1

noncomputable def outputTwice (k : Nat) : Nat := outputIter k 2

private theorem argument_ge_two (k i : Nat) : 2 ≤ argument k i := by
  cases i with
  | zero =>
    have ha := selector_ge_two (x := k + 2) (by omega)
    simp only [argument]
    omega
  | succ i =>
    have ha := a_pos (argument k i)
    simp only [argument]
    omega

private theorem iterate_height_ge_two (k x count : Nat) (hx : 2 ≤ x) :
    2 ≤ iterateHeight k x count := by
  induction count generalizing x with
  | zero => exact hx
  | succ count ih => exact ih _ (argument_ge_two k (x - 1))

private def passes : Nat → Body
  | 0 => []
  | count + 1 => .move (-1) :: .dynCall 1 :: .move 1 :: passes count

private def closeMain : Body := [.staticCall 1, .move (-1)]

private def suffix (k extra : Nat) : Body :=
  List.replicate k (.add 1) ++ (passes (extra + 1) ++ closeMain)

private def main (k extra : Nat) : Body := .staticCall 1 :: suffix k extra

private theorem suffix_append (k extra : Nat) (rest : Body) :
    suffix k extra ++ rest = List.replicate k (.add 1) ++
      (passes (extra + 1) ++ (closeMain ++ rest)) := by
  simp only [suffix, List.append_assoc]

/-- With an absent positive selector, each remaining `<@>` preserves the tape and head. -/
private theorem skip_passes (entry : Body) (count : Nat) (t : Tape) (h : Int) (s x : Nat)
    (hs : 2 ≤ s) (rest : Body) :
    Steps (procs entry) ⟨pair t h s x, h, passes count ++ rest⟩ ⟨pair t h s x, h, rest⟩ := by
  induction count with
  | zero => exact Steps.refl _ _
  | succ count ih =>
    simp only [passes, List.cons_append]
    apply Steps.trans (move_step _ h (-1) _)
    rw [show h + (-1) = h - 1 by omega]
    apply Steps.trans (skip_large_selector entry t h s x hs _)
    apply Steps.trans (move_step _ (h - 1) 1 _)
    rw [Int.sub_add_cancel]
    exact ih

/-- Complete main after the leading call, using the applicable dynamic dispatch rule. -/
private theorem run_suffix (k extra : Nat) (t : Tape) (h : Int) (s x s' x' : Nat) (rest : Body)
    (hs : 2 ≤ s')
    (hd : ∀ tail, Steps (procs (main k extra))
      ⟨pair t h s (x + k), h - 1, .dynCall 1 :: tail⟩ ⟨pair t h s' x', h - 1, tail⟩) :
    Steps (procs (main k extra)) ⟨pair t h s x, h, suffix k extra ++ rest⟩
      ⟨pair t h (s' + x') (2 * x'), h - 1, rest⟩ := by
  rw [suffix_append]
  apply Steps.trans (add_head (main k extra) t h s x k _)
  simp only [passes, List.cons_append]
  apply Steps.trans (move_step _ h (-1) _)
  rw [show h + (-1) = h - 1 by omega]
  apply Steps.trans (hd _)
  apply Steps.trans (move_step _ (h - 1) 1 _)
  rw [Int.sub_add_cancel]
  apply Steps.trans (skip_passes (main k extra) extra t h s' x' hs (closeMain ++ rest))
  apply Steps.trans (multiply (main k extra) t h s' x' hs _)
  change Steps (procs (main k extra))
    ⟨pair t h (s' + x') (2 * x'), h, .move (-1) :: rest⟩ _
  simpa only [show h + (-1) = h - 1 by omega] using
    move_step (procs := procs (main k extra)) (pair t h (s' + x') (2 * x')) h (-1) rest

/-- A call with a zero selector and value `i + 2` reenters main on `i + 1`.
    Its return code acts on the final cell of that reentered main. -/
private theorem recursive_call {k extra i : Nat} {t u : Tape} {h j : Int} {s x : Nat} {rest : Body}
    (hu : BlankLeft u j)
    (hr : Steps (procs (main k extra))
      ⟨pair t h 0 (i + 1), h, main k extra ++ .schedMove 1 :: (finish ++ rest)⟩
      ⟨pair u j s x, j - 1, .schedMove 1 :: (finish ++ rest)⟩) :
    Steps (procs (main k extra)) ⟨pair t h 0 (i + 2), h, .staticCall 1 :: rest⟩
      ⟨pair (pair u j s x) (j - 1) (a s) (f s + 2), j - 1, rest⟩ := by
  apply Steps.trans (begin_call (main k extra) t h 0 (i + 1) rest)
  apply Steps.trans (enter_main (main k extra) t h i (finish ++ rest))
  apply Steps.trans hr
  exact finish_blank (main k extra) u j s x hu rest

private theorem run_reentered (k extra i : Nat) (t : Tape) (h : Int) (ht : BlankLeft t h)
    (rest : Body) :
    ∃ u j x, BlankLeft u j ∧
      Steps (procs (main k extra)) ⟨pair t h 0 (i + 1), h, main k extra ++ rest⟩
        ⟨pair u j (argument k i) x, j - 1, rest⟩ := by
  induction i generalizing t h rest with
  | zero =>
    refine ⟨t, h, 2 * f (k + 2), ht, ?_⟩
    change Steps (procs (main k extra))
      ⟨pair t h 0 1, h, .staticCall 1 :: (suffix k extra ++ rest)⟩ _
    apply Steps.trans (initialize_selector (main k extra) t h _)
    have hs := run_suffix k extra t h 1 2 (a (2 + k)) (f (2 + k)) rest
      (selector_ge_two (by omega)) (dispatch_one (main k extra) t h (2 + k))
    simpa only [Nat.add_comm 2 k, argument] using hs
  | succ i ih =>
    obtain ⟨u, j, x, hu, hr⟩ := ih t h ht (.schedMove 1 :: (finish ++ (suffix k extra ++ rest)))
    let b := argument k i
    let w := pair u j b x
    refine ⟨w, j - 1, 2 * (f b + 2 + k), blank_pair hu b x, ?_⟩
    change Steps (procs (main k extra))
      ⟨pair t h 0 (i + 2), h, .staticCall 1 :: (suffix k extra ++ rest)⟩ _
    apply Steps.trans (recursive_call (rest := suffix k extra ++ rest) hu hr)
    have hb := argument_ge_two k i
    have hs : 2 ≤ a b := selector_ge_two (by dsimp [b]; omega)
    have hf := run_suffix k extra w (j - 1) (a b) (f b + 2) (a b) (f b + 2 + k) rest hs
      (skip_large_selector (main k extra) w (j - 1) (a b) (f b + 2 + k) hs)
    rw [show a b + (f b + 2 + k) = argument k (i + 1) by simp only [argument, b]; omega] at hf
    exact hf

/-- Each pass reenters main on a positive value and returns with blank cells on the left. -/
private theorem run_passes (k extra count x : Nat) (hx : 1 ≤ x) (t : Tape) (h : Int)
    (ht : BlankLeft t h) (rest : Body) :
    ∃ u j, BlankLeft u j ∧
      Steps (procs (main k extra)) ⟨pair t h 0 x, h, passes count ++ rest⟩
        ⟨pair u j 0 (iterateHeight k x count), j, rest⟩ := by
  induction count generalizing x t h with
  | zero => exact ⟨t, h, ht, Steps.refl _ _⟩
  | succ count ih =>
    cases x with
    | zero => omega
    | succ x =>
      obtain ⟨u, j, y, hu, hr⟩ := run_reentered k extra x t h ht
        (.schedMove 1 :: .move 1 :: (passes count ++ rest))
      let b := argument k x
      let w := pair u j b y
      have hw : BlankLeft w (j - 1) := blank_pair hu b y
      have hp : pair w (j - 1) 0 b = w :=
        pair_eq_self (pair_left_blank hu b y) (by simp [w])
      have hb := argument_ge_two k x
      obtain ⟨v, l, hv, hl⟩ := ih b (by dsimp [b]; omega) w (j - 1) hw
      rw [hp] at hl
      refine ⟨v, l, hv, ?_⟩
      simp only [passes, List.cons_append]
      apply Steps.trans (move_step _ h (-1) _)
      rw [show h + (-1) = h - 1 by omega]
      apply Steps.trans (enter_main (main k extra) t h x (.move 1 :: (passes count ++ rest)))
      apply Steps.trans hr
      apply Steps.trans (schedMove_step w (j - 1) 1 _)
      apply Steps.trans (move_step w (j - 1 - 1) 1 _)
      rw [Int.sub_add_cancel]
      exact hl

private theorem run (i extra : Nat) :
    ∃ t h, Steps (procs (main (i + 1) extra)) ⟨Tape.zero, 0, main (i + 1) extra⟩ ⟨t, h, []⟩ ∧
      t h = (outputIter (i + 1) (extra + 1) : Int) := by
  let k := i + 1
  let n := heightIter k (extra + 1)
  have hn : n - 2 + 2 = n := by
    have h := iterate_height_ge_two k (argument k (k - 1)) extra (argument_ge_two k (k - 1))
    change 2 ≤ n at h
    omega
  have hz : BlankLeft Tape.zero 0 := fun _ _ => rfl
  obtain ⟨w, j, hw, hr⟩ := run_passes k extra (extra + 1) k (by dsimp [k]; omega)
    Tape.zero 0 hz closeMain
  obtain ⟨v, l, y, hv, hl⟩ := run_reentered k extra (n - 2) w j hw
    (.schedMove 1 :: (finish ++ [.move (-1)]))
  let b := argument k (n - 2)
  have hc := recursive_call (rest := [.move (-1)]) hv hl
  rw [hn] at hc
  let z := pair (pair v l b y) (l - 1) (a b) (f b + 2)
  refine ⟨z, l - 1 - 1, ?_, pair_left _ _ _ _⟩
  have hzero : pair Tape.zero 0 0 0 = Tape.zero := pair_eq_self rfl rfl
  rw [← hzero]
  apply Steps.trans (staticCall_skip_zero _ 0 1 _ (by simp))
  change Steps (procs (main k extra)) ⟨pair Tape.zero 0 0 0, 0, suffix k extra⟩ _
  have hs := suffix_append k extra []
  simp only [List.append_nil] at hs
  rw [hs]
  apply Steps.trans (add_head (main k extra) Tape.zero 0 0 0 k _)
  rw [Nat.zero_add]
  apply Steps.trans hr
  apply Steps.trans hc
  simpa only [show l - 1 + (-1) = l - 1 - 1 by omega] using
    move_step (procs := procs (main k extra)) z (l - 1) (-1) []

private def passSymbols : Nat → List Symbol
  | 0 => []
  | count + 1 => .left :: .atSign :: .right :: passSymbols count

private def tailSymbols (count : Nat) : List Symbol := passSymbols count ++ [.hash, .left]

private def mainSymbols (k count : Nat) : List Symbol :=
  .hash :: List.replicate k .plus ++ tailSymbols count

private def procSymbols : List Symbol :=
  [.minus, .left, .atSign, .plus, .right, .hash, .plus, .plus]

/-- Source for the main body with `k` pluses and `count` copies of `<@>`. -/
def sourceWithPasses (k count : Nat) : String :=
  renderSymbols (mainSymbols k count ++ [.plus, .minus] ++ procSymbols)

def source (k : Nat) : String := sourceWithPasses k 1

def sourceTwice (k : Nat) : String := sourceWithPasses k 2

private theorem split_cons {s : Symbol} {tail b : List Symbol} {bs : List (List Symbol)}
    (hn : ∀ rest, s = .plus → tail = .minus :: rest → False)
    (ht : splitBodies tail = b :: bs) :
    splitBodies (s :: tail) = (s :: b) :: bs := by
  rw [splitBodies, ht]
  exact hn

private theorem split_tail (count : Nat) :
    splitBodies (tailSymbols count ++ [.plus, .minus] ++ procSymbols) =
      [tailSymbols count, procSymbols] := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [tailSymbols, passSymbols, List.cons_append] at ih ⊢
    rw [split_cons _ (split_cons _ (split_cons _ ih))] <;> simp

private theorem split_source (k count : Nat) :
    splitBodies (mainSymbols k count ++ [.plus, .minus] ++ procSymbols) =
      [mainSymbols k count, procSymbols] := by
  have aux (n : Nat) :
      splitBodies (List.replicate n .plus ++ (tailSymbols count ++ [.plus, .minus] ++ procSymbols)) =
        [List.replicate n .plus ++ tailSymbols count, procSymbols] := by
    induction n with
    | zero => exact split_tail count
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append]
      refine split_cons (fun rest _ he => ?_) ih
      cases n with
      | zero => cases count <;> simp [tailSymbols, passSymbols] at he
      | succ n => simp [List.replicate_succ] at he
  simp only [mainSymbols, List.cons_append, List.append_assoc]
  have h := aux k
  simp only [List.append_assoc] at h
  exact split_cons (by simp) h

private theorem parse_tail (count : Nat) : parseBody (tailSymbols count) = passes count ++ closeMain := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change .move (-1) :: .dynCall 1 :: .move 1 :: parseBody (tailSymbols count) = _
    rw [ih]
    rfl

private theorem parse_main (i extra : Nat) :
    parseBody (mainSymbols (i + 1) (extra + 1)) = main (i + 1) extra := by
  have aux (n : Nat) :
      parseBody (List.replicate n .plus ++ tailSymbols (extra + 1)) = suffix n extra := by
    induction n with
    | zero => exact parse_tail (extra + 1)
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, parseBody_plus, ih, suffix]
  change .staticCall 1 :: .add 1 :: parseBody (List.replicate i .plus ++ tailSymbols (extra + 1)) = _
  rw [aux]
  rfl

private theorem decode_source (i extra : Nat) :
    decode (sourceWithPasses (i + 1) (extra + 1)) = ⟨false, procs (main (i + 1) extra)⟩ := by
  unfold decode sourceWithPasses decodeSymbols
  rw [filterSymbols_renderSymbols, split_source]
  simp only [List.map_cons, List.map_nil, parse_main]
  rfl

theorem length_with_passes (k count : Nat) : progLen (sourceWithPasses k count) = k + 13 + 3 * count := by
  have hp : (passSymbols count).length = 3 * count := by
    induction count with
    | zero => rfl
    | succ count ih => simp [passSymbols, ih, Nat.mul_succ]
  simp [progLen, sourceWithPasses, filterSymbols_renderSymbols, mainSymbols, procSymbols, tailSymbols, hp]
  omega

theorem length (k : Nat) : progLen (source k) = k + 16 := length_with_passes k 1

theorem halts_iter (i extra : Nat) :
    HaltsWith (sourceWithPasses (i + 1) (extra + 1)) 0 (outputIter (i + 1) (extra + 1) : Int) := by
  unfold HaltsWith
  rw [decode_source]
  obtain ⟨t, h, hs, ho⟩ := run i extra
  exact ⟨⟨t, h, []⟩, hs, rfl, ho⟩

theorem halts (i : Nat) : HaltsWith (source (i + 1)) 0 (output (i + 1) : Int) := halts_iter i 0

/-- The source has `i + 1` pluses and `extra + 1` copies of `<@>`. -/
theorem exact_witness_iter (i extra : Nat) :
    ExactWitness (i + 17 + 3 * extra) (outputIter (i + 1) (extra + 1) : Int) := by
  refine ⟨sourceWithPasses (i + 1) (extra + 1), ?_, ?_, halts_iter i extra⟩
  · rw [isIPromo, decode_source]
    rfl
  · rw [length_with_passes]
    omega

theorem exact_witness (i : Nat) : ExactWitness (i + 17) (output (i + 1) : Int) :=
  exact_witness_iter i 0

theorem exact_witness_twice (i : Nat) : ExactWitness (i + 20) (outputTwice (i + 1) : Int) :=
  exact_witness_iter i 1

end Promo.NestedRecords
