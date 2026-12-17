import Promo.SmallRecords

/-!
# iPromo witnesses that move across blank tape

The witness has main body `#`, a run of pluses, and `#<`. Its secondary
procedure is `-<@+>#++`. On a positive selector the secondary procedure
works on a fixed pair of cells. With a zero selector and a head value of
at least two it reenters main, then calls the secondary procedure one
cell farther left.
-/

namespace Promo.DriftRecords

open Steps

/-- The head value after dispatch with selector one. -/
def f (x : Nat) : Nat := iterAffine 2 x

/-- The selector value after dispatch with selector one. -/
def a (x : Nat) : Nat := Bounds.selectorAfterDispatch 2 x

theorem f_eq_pow (x : Nat) : f x = 2 ^ (x + 1) - 2 := iterAffine_two_eq x

theorem a_succ (x : Nat) : a (x + 1) = a x + 1 + f x := rfl

theorem a_pos (x : Nat) : 1 ≤ a x := by
  cases x with
  | zero => decide
  | succ x => rw [a_succ]; omega

theorem a_eq_pow (x : Nat) : a x = 2 ^ (x + 1) - 1 - x := by
  have h : a x + x + 1 = 2 ^ (x + 1) := by
    induction x with
    | zero => rfl
    | succ x ih =>
      rw [a_succ, Nat.pow_succ]
      have hf : f x + 2 = 2 ^ (x + 1) := iterAffine_two x
      omega
  omega

/-- Argument of the final selector-one dispatch, for a call on input
    `i + 2` and a main body with `k` pluses. -/
def argument (k : Nat) : Nat → Nat
  | 0 => a (k + 2)
  | i + 1 =>
    let b := argument k i
    a b + f b + 2 + k

/-- The exact output of the witness whose main body contains `k ≥ 2` pluses. -/
noncomputable def output (k : Nat) : Nat := a (argument k (k - 2))

private theorem argument_pos (k i : Nat) : 1 ≤ argument k i := by
  cases i with
  | zero => exact a_pos _
  | succ i => have h := a_pos (argument k i); simp only [argument]; omega

theorem selector_ge_two {x : Nat} (hx : 1 ≤ x) : 2 ≤ a x := by
  cases x with
  | zero => omega
  | succ x => rw [a_succ]; have h := a_pos x; omega

private def suffix (k : Nat) : Body :=
  List.replicate k (.add 1) ++ [.staticCall 1, .move (-1)]

private theorem suffix_append (k : Nat) (rest : Body) :
    suffix k ++ rest = List.replicate k (.add 1) ++ (.staticCall 1 :: .move (-1) :: rest) := by
  unfold suffix
  rw [List.append_assoc]
  rfl

private def main (k : Nat) : Body := .staticCall 1 :: suffix k

/-! ## Shared two-cell execution summaries -/

namespace Dispatch

private abbrev procedure : Body := Bounds.recordProc 2

def procs (entry : Body) : List Body := [entry, procedure]

def finish : Body := [.add 1, .move 1, .staticCall 1, .add 1, .add 1]

def pair (t : Tape) (h : Int) (s x : Nat) : Tape :=
  fun i => if i = h then x else if i = h - 1 then s else t i

@[simp] theorem pair_head (t : Tape) (h : Int) (s x : Nat) :
    pair t h s x h = (x : Int) := by simp [pair]

@[simp] theorem pair_left (t : Tape) (h : Int) (s x : Nat) :
    pair t h s x (h - 1) = (s : Int) := by
  simp [pair, show h - 1 ≠ h by omega]

theorem pair_eq_self {t : Tape} {h : Int} {s x : Nat}
    (hs : t (h - 1) = (s : Int)) (hx : t h = (x : Int)) :
    pair t h s x = t := by
  funext i
  by_cases hh : i = h
  · subst i; simp [hx]
  by_cases hl : i = h - 1
  · subst i; simp [hs]
  simp [pair, hh, hl]

private theorem pair_add_head (t : Tape) (h : Int) (s x y : Nat) (d : Int)
    (hy : (x : Int) + d = (y : Int)) :
    (pair t h s x).add h d = pair t h s y := by
  funext i
  by_cases hi : i = h
  · subst i; simpa using hy
  simp [Tape.add, pair, hi]

private theorem pair_add_left (t : Tape) (h : Int) (s x : Nat) :
    (pair t h s x).add (h - 1) 1 = pair t h (s + 1) x := by
  funext i
  by_cases hi : i = h - 1
  · subst i; simp
  by_cases hh : i = h
  · subst i; simp [hi]
  simp [Tape.add, pair, hi, hh]

theorem add_head (entry : Body) (t : Tape) (h : Int) (s x count : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h s x, h, List.replicate count (.add 1) ++ rest⟩
      ⟨pair t h s (x + count), h, rest⟩ := by
  have hs := add_ones (procs entry) count (pair t h s x) h rest
  rw [pair_add_head t h s x (x + count) count (by omega)] at hs
  exact hs

private theorem decrement_move (entry : Body) (t : Tape) (h : Int) (s x : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h s (x + 1), h, .add (-1) :: .move (-1) :: rest⟩
      ⟨pair t h s x, h - 1, rest⟩ := by
  apply Steps.trans (add_step _ h (-1) _)
  rw [pair_add_head t h s (x + 1) x (-1) (by omega)]
  simpa only [show h + (-1) = h - 1 by omega] using
    move_step (procs := procs entry) (pair t h s x) h (-1) rest

theorem begin_call (entry : Body) (t : Tape) (h : Int) (s x : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h s (x + 1), h, .staticCall 1 :: rest⟩
      ⟨pair t h s x, h - 1, .dynCall 1 :: (finish ++ rest)⟩ := by
  apply Steps.trans (staticCall_enter _ h 1 procedure rest (by simp; omega) rfl)
  exact decrement_move entry t h s x _

private theorem raise_left (entry : Body) (t : Tape) (h : Int) (s x : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h s x, h - 1, .add 1 :: .move 1 :: rest⟩
      ⟨pair t h (s + 1) x, h, rest⟩ := by
  apply Steps.trans (add_step _ (h - 1) 1 _)
  rw [pair_add_left]
  simpa only [Int.sub_add_cancel] using
    move_step (procs := procs entry) (pair t h (s + 1) x) (h - 1) 1 rest

private theorem skip_zero (entry : Body) (t : Tape) (h : Int) (s : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h s 0, h - 1, .dynCall 1 :: rest⟩
      ⟨pair t h s 0, h - 1, rest⟩ := by
  have hs := dynCall_skip_zero (procs := procs entry) (pair t h s 0) (h - 1) 1 rest
    (by simp)
  rw [show h - 1 + (1 : Nat) = h by omega] at hs
  exact hs.trans (schedMove_step _ h 1 rest)

theorem skip_large_selector (entry : Body) (t : Tape) (h : Int) (s x : Nat)
    (hs : 2 ≤ s) (rest : Body) :
    Steps (procs entry) ⟨pair t h s x, h - 1, .dynCall 1 :: rest⟩
      ⟨pair t h s x, h - 1, rest⟩ := by
  have hget : getProc? (procs entry) s = none := List.getElem?_eq_none hs
  have hj := dynCall_skip_absent (pair t h s x) (h - 1) 1 s rest (by simp) hget
  rw [show h - 1 + (1 : Nat) = h by omega] at hj
  exact hj.trans (schedMove_step _ h 1 rest)

theorem multiply (entry : Body) (t : Tape) (h : Int) (s x : Nat)
    (hs : 2 ≤ s) (rest : Body) :
    Steps (procs entry) ⟨pair t h s x, h, .staticCall 1 :: rest⟩
      ⟨pair t h (s + x) (2 * x), h, rest⟩ := by
  induction x generalizing s rest with
  | zero =>
    simpa using staticCall_skip_zero (procs := procs entry) (pair t h s 0) h 1 rest (by simp)
  | succ x ih =>
    apply Steps.trans (begin_call entry t h s x rest)
    apply Steps.trans (skip_large_selector entry t h s x hs _)
    change Steps (procs entry)
      ⟨pair t h s x, h - 1, .add 1 :: .move 1 :: .staticCall 1 :: List.replicate 2 (.add 1) ++ rest⟩ _
    apply Steps.trans (raise_left entry t h s x _)
    apply Steps.trans (ih (s + 1) (by omega) _)
    rw [Nat.mul_succ, show s + (x + 1) = s + 1 + x by omega]
    exact add_head entry t h (s + 1 + x) (2 * x) 2 rest

private theorem finish_positive (entry : Body) (t : Tape) (h : Int) (s x : Nat)
    (hs : 1 ≤ s) (rest : Body) :
    Steps (procs entry) ⟨pair t h s x, h - 1, finish ++ rest⟩
      ⟨pair t h (s + 1 + x) (2 * (x + 1)), h, rest⟩ := by
  apply Steps.trans (raise_left entry t h s x _)
  apply Steps.trans (multiply entry t h (s + 1) x (by omega) _)
  rw [Nat.mul_succ]
  exact add_head entry t h (s + 1 + x) (2 * x) 2 rest

theorem dispatch_one (entry : Body) (t : Tape) (h : Int) (x : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h 1 x, h - 1, .dynCall 1 :: rest⟩
      ⟨pair t h (a x) (f x), h - 1, rest⟩ := by
  induction x generalizing rest with
  | zero => exact skip_zero entry t h 1 rest
  | succ x ih =>
    have hj := dynCall_enter (procs := procs entry) (pair t h 1 (x + 1)) (h - 1) 1 1
      procedure rest (by simp) (by simp; omega) rfl
    rw [show h - 1 + (1 : Nat) = h by omega] at hj
    apply Steps.trans hj
    apply Steps.trans (decrement_move entry t h 1 x _)
    apply Steps.trans (ih (finish ++ .schedMove 1 :: rest))
    apply Steps.trans (finish_positive entry t h (a x) (f x) (a_pos x) _)
    exact schedMove_step _ h 1 rest

theorem run_one (entry : Body) (t : Tape) (h : Int) (x : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h 1 x, h, .staticCall 1 :: rest⟩
      ⟨pair t h (a x) (f x), h, rest⟩ := by
  cases x with
  | zero => exact staticCall_skip_zero _ h 1 rest (by simp)
  | succ x =>
    apply Steps.trans (begin_call entry t h 1 x rest)
    apply Steps.trans (dispatch_one entry t h x _)
    exact finish_positive entry t h (a x) (f x) (a_pos x) rest

theorem initialize_selector (entry : Body) (t : Tape) (h : Int) (rest : Body) :
    Steps (procs entry) ⟨pair t h 0 1, h, .staticCall 1 :: rest⟩
      ⟨pair t h 1 2, h, rest⟩ := by
  apply Steps.trans (begin_call entry t h 0 0 rest)
  apply Steps.trans (skip_zero entry t h 0 _)
  apply Steps.trans (raise_left entry t h 0 0 _)
  apply Steps.trans (staticCall_skip_zero _ h 1 _ (by simp))
  exact add_head entry t h 1 0 2 rest

def BlankLeft (t : Tape) (h : Int) : Prop :=
  ∀ i, i < h - 1 → t i = 0

theorem pair_left_blank {t : Tape} {h : Int} (ht : BlankLeft t h)
    (s x : Nat) : pair t h s x (h - 1 - 1) = 0 := by
  simp [pair, show h - 1 - 1 ≠ h by omega, show h - 1 - 1 ≠ h - 1 by omega,
    ht (h - 1 - 1) (by omega)]

theorem blank_pair {t : Tape} {h : Int} (ht : BlankLeft t h)
    (s x : Nat) : BlankLeft (pair t h s x) (h - 1) := by
  intro i hi
  simp [pair, show i ≠ h by omega, show i ≠ h - 1 by omega, ht i (by omega)]

theorem finish_blank (entry : Body) (t : Tape) (h : Int) (s x : Nat)
    (ht : BlankLeft t h) (rest : Body) :
    Steps (procs entry)
      ⟨pair t h s x, h - 1, .schedMove 1 :: (finish ++ rest)⟩
      ⟨pair (pair t h s x) (h - 1) (a s) (f s + 2), h - 1, rest⟩ := by
  let u := pair t h s x
  have he : pair u (h - 1) 0 s = u := pair_eq_self (pair_left_blank ht s x) (by simp [u])
  have hs : Steps (procs entry) ⟨pair u (h - 1) 0 s, h - 1 - 1, finish ++ rest⟩
      ⟨pair u (h - 1) (a s) (f s + 2), h - 1, rest⟩ := by
    apply Steps.trans (raise_left entry u (h - 1) 0 s _)
    apply Steps.trans (run_one entry u (h - 1) s _)
    exact add_head entry u (h - 1) (a s) (f s) 2 rest
  rw [he] at hs
  exact (schedMove_step _ (h - 1) 1 _).trans hs

theorem enter_main (entry : Body) (t : Tape) (h : Int) (x : Nat) (rest : Body) :
    Steps (procs entry) ⟨pair t h 0 (x + 1), h - 1, .dynCall 1 :: rest⟩
      ⟨pair t h 0 (x + 1), h, entry ++ .schedMove 1 :: rest⟩ := by
  have hs := dynCall_enter (procs := procs entry) (pair t h 0 (x + 1)) (h - 1) 1 0
    entry rest (by simp) (by simp; omega) rfl
  rw [show h - 1 + (1 : Nat) = h by omega] at hs
  exact hs

end Dispatch

open Dispatch

private theorem shift_left (k i : Nat) (t : Tape) (h : Int) (ht : BlankLeft t h) (rest : Body) :
    ∃ u j, BlankLeft u j ∧
      Steps (procs (main k)) ⟨pair t h 0 (i + 2), h, .staticCall 1 :: rest⟩
        ⟨pair u j (a (argument k i)) (f (argument k i) + 2), j, rest⟩ := by
  induction i generalizing t h rest with
  | zero =>
    refine ⟨pair t h (a (k + 2)) (f (k + 2)), h - 1, blank_pair ht _ _, ?_⟩
    apply Steps.trans (begin_call (main k) t h 0 1 rest)
    apply Steps.trans (enter_main (main k) t h 0 (finish ++ rest))
    apply Steps.trans (initialize_selector (main k) t h _)
    change Steps (procs (main k))
      ⟨pair t h 1 2, h, suffix k ++ .schedMove 1 :: (finish ++ rest)⟩ _
    rw [suffix_append]
    apply Steps.trans (add_head (main k) t h 1 2 k _)
    rw [Nat.add_comm 2 k]
    apply Steps.trans (run_one (main k) t h (k + 2) _)
    apply Steps.trans (move_step _ h (-1) _)
    rw [show h + (-1) = h - 1 by omega]
    exact finish_blank (main k) t h _ _ ht rest
  | succ i ih =>
    let b := argument k i
    obtain ⟨u, j, hu, hr⟩ := ih t h ht (suffix k ++ .schedMove 1 :: (finish ++ rest))
    let s := a b + f b + 2 + k
    refine ⟨pair u j s (2 * (f b + 2 + k)), j - 1, blank_pair hu _ _, ?_⟩
    apply Steps.trans (begin_call (main k) t h 0 (i + 2) rest)
    apply Steps.trans (enter_main (main k) t h (i + 1) (finish ++ rest))
    apply Steps.trans hr
    rw [suffix_append]
    apply Steps.trans (add_head (main k) u j (a b) (f b + 2) k _)
    have hm := multiply (main k) u j (a b) (f b + 2 + k) (selector_ge_two (argument_pos k i))
    rw [show a b + (f b + 2 + k) = s by dsimp [s]; omega] at hm
    apply Steps.trans (hm _)
    apply Steps.trans (move_step _ j (-1) _)
    rw [show j + (-1) = j - 1 by omega]
    exact finish_blank (main k) u j s _ hu rest

private theorem run (i : Nat) :
    ∃ t h, Steps (procs (main (i + 2))) ⟨Tape.zero, 0, main (i + 2)⟩ ⟨t, h, []⟩ ∧
      t h = (output (i + 2) : Int) := by
  have hb : BlankLeft Tape.zero 0 := fun _ _ => rfl
  obtain ⟨u, j, _, hr⟩ := shift_left (i + 2) i Tape.zero 0 hb [.move (-1)]
  refine ⟨pair u j (a (argument (i + 2) i)) (f (argument (i + 2) i) + 2), j - 1, ?_, ?_⟩
  · have hzero : pair Tape.zero 0 0 0 = Tape.zero := pair_eq_self rfl rfl
    rw [← hzero]
    apply Steps.trans (staticCall_skip_zero _ 0 1 _ (by simp))
    apply Steps.trans (add_head (main (i + 2)) Tape.zero 0 0 0 (i + 2) _)
    rw [Nat.zero_add]
    apply Steps.trans hr
    simpa only [show j + (-1) = j - 1 by omega] using
      move_step (procs := procs (main (i + 2))) _ j (-1) []
  · rw [pair_left, output, Nat.add_sub_cancel]

private def mainSymbols (k : Nat) : List Symbol :=
  .hash :: List.replicate k .plus ++ [.hash, .left]

private def procSymbols : List Symbol :=
  [.minus, .left, .atSign, .plus, .right, .hash, .plus, .plus]

/-- Source for the main body with `k` pluses and procedure `-<@+>#++`. -/
def source (k : Nat) : String :=
  renderSymbols (mainSymbols k ++ [.plus, .minus] ++ procSymbols)

private theorem split_source (k : Nat) :
    splitBodies (mainSymbols k ++ [.plus, .minus] ++ procSymbols) =
      [mainSymbols k, procSymbols] := by
  have aux (n : Nat) : splitBodies (List.replicate n .plus ++ [.hash, .left, .plus, .minus] ++ procSymbols) =
      [List.replicate n .plus ++ [.hash, .left], procSymbols] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, splitBodies] at ih ⊢
        rw [ih]
  simp only [mainSymbols, List.cons_append, List.append_assoc, List.nil_append]
  have h := aux k
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  rw [splitBodies, h]
  simp

private theorem parse_main (k : Nat) : parseBody (mainSymbols (k + 1)) = main (k + 1) := by
  have aux (n : Nat) : parseBody (List.replicate n .plus ++ [.hash, .left]) = suffix n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, parseBody_plus, ih, suffix]
  change .staticCall 1 :: .add 1 :: parseBody (List.replicate k .plus ++ [.hash, .left]) = _
  rw [aux]
  rfl

private theorem decode_source (i : Nat) : decode (source (i + 2)) = ⟨false, procs (main (i + 2))⟩ := by
  unfold decode source decodeSymbols
  rw [filterSymbols_renderSymbols, split_source]
  simp only [List.map_cons, List.map_nil, parse_main]
  rfl

theorem length (k : Nat) : progLen (source k) = k + 13 := by
  simp [progLen, source, filterSymbols_renderSymbols, mainSymbols, procSymbols]

theorem halts (i : Nat) : HaltsWith (source (i + 2)) 0 (output (i + 2) : Int) := by
  unfold HaltsWith
  rw [decode_source]
  obtain ⟨t, h, hs, ho⟩ := run i
  exact ⟨⟨t, h, []⟩, hs, rfl, ho⟩

theorem exact_witness (i : Nat) : ExactWitness (i + 15) (output (i + 2) : Int) := by
  refine ⟨source (i + 2), ?_, length (i + 2), halts i⟩
  rw [isIPromo, decode_source]
  rfl

end Promo.DriftRecords
