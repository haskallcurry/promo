import Promo.Bounds
import Promo.SmallUpper

namespace Promo.Kolmogorov

/-!
# Certified Kolmogorov Complexity Upper Bounds for Promo

This module establishes machine-checked kernel proofs of `Kᵢ(z) ≤ n` (`KiLe z n`):

1. **Direct bounds from Busy Beaver and Selector witnesses**, including:
   - `Kᵢ(11) ≤ 10` (`>+<@>+++++`), `Kᵢ(13) ≤ 11` (`>+<@>++++++`)
   - `Kᵢ(12) ≤ 11` (`>++<@>+++++`)
   - `Kᵢ(1092) ≤ 15` (`#++#+--<@+>#+++`)
   - `Kᵢ(268435428) ≤ 15` (`#++#<+--<@+>#++`)
   - `Kᵢ(2548) ≤ 16` (`+#-#+--#++<+@->+`), `Kᵢ(3069) ≤ 16` (`++#+#+--#+<+@->+`),
     `Kᵢ(8188) ≤ 16` (`++#-#+--#++<+@->`), `Kᵢ(265716) ≤ 16` (`+#+#+--#+++<+@->`)
   - `Kᵢ(9837) ≤ 17` (`+#--#+--#+++<+@->`), `Kᵢ(2391483) ≤ 17` (`++#+#+--#<+@->+++`)
   - `Kᵢ(2^256 - 2) ≤ 18` (`++#+#+#+--#<+@->++`), `Kᵢ(10000) ≤ 21` (`++++#+--#+++<+@->++++`)
2. **Verified universal balanced-Horner encoder** using procedure 1 = `-# +^b` and
   `<>` as a 2-character zero-digit separator, proving:
   - `∀ z : Nat, KiLe z (bestBalancedLen z)` (valid for *every* natural number `z`)
   - **`∀ z : Nat, z ≤ 10000 → KiLe z 25`** (certifying the uniform upper bound `25`
     across the entire `0..10000` range of `bounds/kolmogorov.tsv`).
-/

open Promo.Bounds

/-! ## Certified bounds from Busy Beaver witnesses -/

theorem ki_11_le_10 : KiLe 11 10 := exact_10_improved.toKiLe

theorem exact_11_twelve : ExactWitness 11 12 := by
  let src := ">++<@>+++++"
  let p := decode src
  have h : SmallUpper.haltWithin p.procs 24 ⟨[], 0, (getProc? p.procs 0).getD []⟩ = some 12 := rfl
  obtain ⟨n, c, hs, hp, ho⟩ := SmallUpper.haltWithin_sound h
  exact ⟨src, rfl, rfl, c, ⟨n, hs⟩, hp, ho⟩

theorem ki_12_le_11 : KiLe 12 11 := exact_11_twelve.toKiLe
theorem ki_13_le_11 : KiLe 13 11 := exact_11_improved.toKiLe
theorem ki_21_le_12 : KiLe 21 12 := exact_12.toKiLe
theorem ki_39_le_13 : KiLe 39 13 := exact_13.toKiLe
theorem ki_84_le_14 : KiLe 84 14 := exact_14.toKiLe
theorem ki_273_le_15 : KiLe 273 15 := exact_15_improved.toKiLe
theorem ki_1092_le_15 : KiLe 1092 15 := exact_15_record.toKiLe
theorem ki_268435428_le_15 : KiLe 268435428 15 := exact_15_drift.toKiLe
theorem ki_1092_le_16 : KiLe 1092 16 := exact_16_improved.toKiLe
theorem ki_21844_le_16 : KiLe 21844 16 := exact_16_intermediate.toKiLe
theorem ki_265716_le_16 : KiLe 265716 16 := exact_16_record.toKiLe
theorem ki_3255_le_17 : KiLe 3255 17 := exact_17_improved.toKiLe
theorem ki_2391483_le_17 : KiLe 2391483 17 := Selector.exact_17_compact.toKiLe
theorem ki_17684_le_18 : KiLe 17684 18 := exact_18_improved.toKiLe
theorem ki_two_pow_256_sub_2_le_18 : KiLe ((2 : Int) ^ 256 - 2) 18 :=
  Selector.exact_18_compact.toKiLe
theorem ki_81905_le_19 : KiLe 81905 19 := exact_19_improved.toKiLe
theorem ki_2391483_le_20 : KiLe 2391483 20 := exact_20.toKiLe
theorem ki_bb21_le_21 : KiLe bb21Target 21 := exact_21.toKiLe
theorem ki_drift_output_three_le_16 : KiLe (DriftRecords.output 3 : Int) 16 := exact_16_drift.toKiLe
theorem ki_drift_output_four_le_17 : KiLe (DriftRecords.output 4 : Int) 17 := exact_17_drift.toKiLe
theorem ki_drift_output_five_le_18 : KiLe (DriftRecords.output 5 : Int) 18 := exact_18_drift.toKiLe
theorem ki_drift_output_six_le_19 : KiLe (DriftRecords.output 6 : Int) 19 := exact_19_drift.toKiLe
theorem ki_drift_output_seven_le_20 : KiLe (DriftRecords.output 7 : Int) 20 := exact_20_drift.toKiLe
theorem ki_hyper_output20_le_20 : KiLe (Hyper.output20 : Int) 20 := exact_20_record.toKiLe
theorem ki_hyper_output21_le_21 : KiLe (Hyper.output21 : Int) 21 := exact_21_record.toKiLe
theorem ki_hyper_output22_le_22 : KiLe (Hyper.output22 : Int) 22 := exact_22_record.toKiLe

theorem ki_nested_output_one_le_17 : KiLe (NestedRecords.output 1 : Int) 17 := exact_17_nested.toKiLe
theorem ki_nested_output_two_le_18 : KiLe (NestedRecords.output 2 : Int) 18 := exact_18_nested.toKiLe
theorem ki_nested_output_three_le_19 : KiLe (NestedRecords.output 3 : Int) 19 := exact_19_nested.toKiLe
theorem ki_nested_output_twice_one_le_20 : KiLe (NestedRecords.outputTwice 1 : Int) 20 := exact_20_nested.toKiLe
theorem ki_nested_output_twice_two_le_21 : KiLe (NestedRecords.outputTwice 2 : Int) 21 := exact_21_nested.toKiLe
theorem ki_nested_output_twice_three_le_22 : KiLe (NestedRecords.outputTwice 3 : Int) 22 := exact_22_nested.toKiLe

theorem all_certified_kolmogorov_bounds :
    ∀ entry ∈ certifiedBusyBeaverTable, KiLe entry.2 entry.1 := by
  intro entry hmem
  exact (all_certified_exact_witnesses entry hmem).toKiLe

/-! ## Additional certified Selector witnesses in `0..10000` -/

private theorem selector_one_call (src : String) (a b x : Nat) (len : Nat)
    (hmain : decode src = ⟨false, [List.replicate x (.add 1) ++ [.staticCall 1], Selector.body a b]⟩)
    (hlen : progLen src = len) :
    ExactWitness len (Selector.output a b x : Int) := by
  refine ⟨src, by simp [isIPromo, hmain], hlen, ?_⟩
  unfold HaltsWith
  rw [hmain]
  refine ⟨⟨Tape.zero.set 0 (Selector.output a b x : Int), 0, []⟩, ?_, rfl, by simp⟩
  change Steps [List.replicate x (.add 1) ++ [.staticCall 1], Selector.body a b]
    ⟨Tape.zero, 0, List.replicate x (.add 1) ++ [.staticCall 1]⟩ _
  apply Steps.trans (Steps.add_ones _ x Tape.zero 0 [.staticCall 1])
  have hrun := Selector.run_zero (List.replicate x (.add 1) ++ [.staticCall 1]) a b x
    (t := Tape.zero.add 0 (x : Int)) (h := 0) (by simp [Tape.zero]) (by simp [Tape.zero]) []
  simpa only [Tape.add_eq_set, Tape.set_set_self] using hrun

private theorem selector_two_calls (src : String) (a b x : Nat) (d : Int) (x2 : Nat) (len : Nat)
    (hbody : List Instr)
    (hmain : decode src = ⟨false, [List.replicate x (.add 1) ++ [.staticCall 1] ++ hbody ++ [.staticCall 1], Selector.body a b]⟩)
    (hlen : progLen src = len)
    (hstep : ∀ t : Tape, t 0 = (Selector.output a b x : Int) → t (-1) = 0 →
      Steps [List.replicate x (.add 1) ++ [.staticCall 1] ++ hbody ++ [.staticCall 1], Selector.body a b]
        ⟨t, 0, hbody ++ [.staticCall 1]⟩ ⟨t.add 0 d, 0, [.staticCall 1]⟩)
    (hx2 : (Selector.output a b x : Int) + d = (x2 : Int)) :
    ExactWitness len (Selector.output a b x2 : Int) := by
  let main := List.replicate x (.add 1) ++ [.staticCall 1] ++ hbody ++ [.staticCall 1]
  let procs := [main, Selector.body a b]
  refine ⟨src, by simp [isIPromo, hmain], hlen, ?_⟩
  unfold HaltsWith
  rw [hmain]
  refine ⟨⟨Tape.zero.set 0 (Selector.output a b x2 : Int), 0, []⟩, ?_, rfl, by simp⟩
  change Steps procs ⟨Tape.zero, 0, main⟩ _
  have h1 : Steps procs ⟨Tape.zero, 0, main⟩
      ⟨Tape.zero.add 0 (x : Int), 0, .staticCall 1 :: (hbody ++ [.staticCall 1])⟩ := by
    simpa only [main, List.append_assoc, List.singleton_append] using
      Steps.add_ones procs x Tape.zero 0 (.staticCall 1 :: (hbody ++ [.staticCall 1]))
  apply Steps.trans h1
  let t1 := (Tape.zero.add 0 (x : Int)).set 0 (Selector.output a b x : Int)
  have h2 := Selector.run_zero main a b x (t := Tape.zero.add 0 (x : Int)) (h := 0)
    (by simp [Tape.zero]) (by simp [Tape.zero]) (hbody ++ [.staticCall 1])
  apply Steps.trans h2
  have h3 := hstep t1 (by simp [t1]) (by simp [t1, Tape.zero])
  apply Steps.trans h3
  have h4 := Selector.run_zero main a b x2 (t := t1.add 0 d) (h := 0)
    (by simp [t1, hx2]) (by simp [t1, Tape.zero]) []
  simpa only [t1, Tape.add_eq_set, Tape.set_set_self] using h4

theorem exact_8188_len16 : ExactWitness 16 8188 := by
  have h := selector_two_calls "++#-#+--#++<+@->" 2 0 2 (-1) 11 16 [.add (-1)]
    (by decide) (by decide)
    (fun t _ _ => Steps.add_step _ 0 (-1) [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 2 0 11 : Int) = 8188 by decide] using h

theorem exact_3069_len16 : ExactWitness 16 3069 := by
  have h := selector_two_calls "++#+#+--#+<+@->+" 1 1 2 1 10 16 [.add 1]
    (by decide) (by decide)
    (fun t _ _ => Steps.add_step _ 0 1 [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 1 1 10 : Int) = 3069 by decide] using h

theorem exact_2548_len16 : ExactWitness 16 2548 := by
  have h := selector_two_calls "+#-#+--#++<+@->+" 2 1 1 (-1) 6 16 [.add (-1)]
    (by decide) (by decide)
    (fun t _ _ => Steps.add_step _ 0 (-1) [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 2 1 6 : Int) = 2548 by decide] using h

theorem exact_9837_len17 : ExactWitness 17 9837 := by
  have h := selector_two_calls "+#--#+--#+++<+@->" 3 0 1 (-2) 7 17 [.add (-1), .add (-1)]
    (by decide) (by decide)
    (fun t _ _ => by simpa using Steps.sub_ones _ 2 t 0 [.staticCall 1]) (by decide)
  simpa only [show (Selector.output 3 0 7 : Int) = 9837 by decide] using h

theorem exact_10000_len21 : ExactWitness 21 10000 := by
  have h := selector_one_call "++++#+--#+++<+@->++++" 3 4 4 21 (by decide) (by decide)
  simpa only [show (Selector.output 3 4 4 : Int) = 10000 by decide] using h

theorem ki_2548_le_16  : KiLe 2548 16  := exact_2548_len16.toKiLe
theorem ki_3069_le_16  : KiLe 3069 16  := exact_3069_len16.toKiLe
theorem ki_8188_le_16  : KiLe 8188 16  := exact_8188_len16.toKiLe
theorem ki_9837_le_17  : KiLe 9837 17  := exact_9837_len17.toKiLe
theorem ki_10000_le_21 : KiLe 10000 21 := exact_10000_len21.toKiLe

/-! ## Verified Balanced-Horner Encoder for Arbitrary `z : Nat` -/

/-- A balanced signed digit step in base `b`:
    - `zero`: multiply by `b` (followed by `<>` if non-final, to prevent merging with next `#`)
    - `pos d` (`d ≥ 1`): multiply by `b` and add `d`
    - `neg d` (`d ≥ 1`): multiply by `b` and subtract `d` -/
inductive HornerDigit where
  | zero
  | pos (d : Nat)
  | neg (d : Nat)
  deriving DecidableEq, Repr

namespace HornerDigit

def syms (isLast : Bool) : HornerDigit → List Symbol
  | .zero  => if isLast then [.hash] else [.hash, .left, .right]
  | .pos d => .hash :: List.replicate d .plus
  | .neg d => .hash :: List.replicate d .minus

def instrs (isLast : Bool) : HornerDigit → Body
  | .zero  => if isLast then [.staticCall 1] else [.staticCall 1, .move (-1), .move 1]
  | .pos d => .staticCall 1 :: List.replicate d (.add 1)
  | .neg d => .staticCall 1 :: List.replicate d (.add (-1))

def len (isLast : Bool) : HornerDigit → Nat
  | .zero  => if isLast then 1 else 3
  | .pos d => 1 + d
  | .neg d => 1 + d

@[simp] theorem syms_length (isLast : Bool) (d : HornerDigit) :
    (d.syms isLast).length = d.len isLast := by
  cases d <;> cases isLast <;> simp [syms, len, Nat.add_comm]

end HornerDigit

/-- Emit the symbol list for a sequence of Horner digits after the initial `+^init`. -/
def emitDigits : List HornerDigit → List Symbol
  | [] => []
  | [d] => d.syms true
  | d :: rest => d.syms false ++ emitDigits rest

/-- Emit the instruction list for a sequence of Horner digits. -/
def instrsDigits : List HornerDigit → Body
  | [] => []
  | [d] => d.instrs true
  | d :: rest => d.instrs false ++ instrsDigits rest

/-- Exact length of `emitDigits ds`. -/
def digitsLen : List HornerDigit → Nat
  | [] => 0
  | [d] => d.len true
  | d :: rest => d.len false + digitsLen rest

theorem emitDigits_length (ds : List HornerDigit) : (emitDigits ds).length = digitsLen ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    cases rest with
    | nil => simp [emitDigits, digitsLen]
    | cons d2 rest2 =>
      simp only [emitDigits, digitsLen, List.length_append, HornerDigit.syms_length]
      rw [ih]

/-- Evaluate a Horner program `(init, ds)` in base `b`, ensuring every intermediate value is ≥ 0. -/
def evalDigits (b : Nat) (acc : Nat) : List HornerDigit → Option Nat
  | [] => some acc
  | .zero :: rest => evalDigits b (b * acc) rest
  | .pos d :: rest => evalDigits b (b * acc + d) rest
  | .neg d :: rest =>
    if d ≤ b * acc then evalDigits b (b * acc - d) rest else none

/-- Full symbol sequence of a balanced-Horner program:
    `+^init ++ emitDigits ds ++ +- ++ -# ++ +^b`. -/
def hornerSyms (b init : Nat) (ds : List HornerDigit) : List Symbol :=
  List.replicate init .plus ++ emitDigits ds ++
    [.plus, .minus, .minus, .hash] ++ List.replicate b .plus

theorem hornerSyms_length (b init : Nat) (ds : List HornerDigit) :
    (hornerSyms b init ds).length = init + digitsLen ds + 4 + b := by
  simp only [hornerSyms, List.length_append, List.length_replicate, emitDigits_length,
    List.length_cons, List.length_nil]

/-- Every digit in `ds` is well-formed (`pos d` and `neg d` have `d ≥ 1`). -/
def digitsValid : List HornerDigit → Prop
  | [] => True
  | .zero :: rest => digitsValid rest
  | .pos d :: rest => 1 ≤ d ∧ digitsValid rest
  | .neg d :: rest => 1 ≤ d ∧ digitsValid rest

/-! ### Decoding lemmas for `hornerSyms` -/

private theorem splitBodies_cons_nonplus (s : Symbol) (hs : s ≠ .plus) (rest : List Symbol)
    (hd : List Symbol) (bs : List (List Symbol)) (h : splitBodies rest = hd :: bs) :
    splitBodies (s :: rest) = (s :: hd) :: bs := by
  cases s with
  | plus => exact absurd rfl hs
  | minus | left | right | hash | atSign =>
    simp [splitBodies, h]

private theorem splitBodies_cons_plus (rest : List Symbol) (hnd : ∀ r, rest ≠ .minus :: r)
    (hd : List Symbol) (bs : List (List Symbol)) (h : splitBodies rest = hd :: bs) :
    splitBodies (.plus :: rest) = (.plus :: hd) :: bs := by
  cases rest with
  | nil =>
    simp [splitBodies] at h ⊢
    exact h
  | cons s r =>
    cases s with
    | minus => exact absurd rfl (hnd r)
    | plus | left | right | hash | atSign =>
      change (match splitBodies (_ :: r) with
        | [] => [[Symbol.plus]]
        | b :: bs => (Symbol.plus :: b) :: bs) = _
      rw [h]

private theorem splitBodies_replicate_plus (k : Nat) (tail : List Symbol)
    (hnd : ∀ r, tail ≠ .minus :: r)
    (hd : List Symbol) (bs : List (List Symbol)) (htail : splitBodies tail = hd :: bs) :
    splitBodies (List.replicate k .plus ++ tail) = (List.replicate k .plus ++ hd) :: bs := by
  induction k with
  | zero => simpa using htail
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply splitBodies_cons_plus
    · intro r hr
      cases j with
      | zero => exact hnd r (by simpa using hr)
      | succ m => simp [List.replicate_succ] at hr
    · exact ih

private theorem splitBodies_replicate_minus (k : Nat) (tail : List Symbol)
    (hd : List Symbol) (bs : List (List Symbol)) (htail : splitBodies tail = hd :: bs) :
    splitBodies (List.replicate k .minus ++ tail) = (List.replicate k .minus ++ hd) :: bs := by
  induction k with
  | zero => simpa using htail
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact splitBodies_cons_nonplus .minus (by decide) _ _ _ ih

private theorem splitBodies_proc1 (b : Nat) :
    splitBodies (.minus :: .hash :: List.replicate b .plus) =
      [.minus :: .hash :: List.replicate b .plus] := by
  have h1 : splitBodies (List.replicate b .plus) = [List.replicate b .plus] := by
    have h := splitBodies_replicate_plus b [] (by intro r hr; cases hr) [] [] rfl
    simpa using h
  have h2 := splitBodies_cons_nonplus .hash (by decide) _ _ _ h1
  exact splitBodies_cons_nonplus .minus (by decide) _ _ _ h2

private theorem splitBodies_sep_proc1 (b : Nat) :
    splitBodies (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus) =
      [[], .minus :: .hash :: List.replicate b .plus] := by
  change [] :: splitBodies (.minus :: .hash :: List.replicate b .plus) = _
  rw [splitBodies_proc1]

private theorem splitBodies_emitDigits (ds : List HornerDigit) (b : Nat) :
    splitBodies (emitDigits ds ++ (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus)) =
      [emitDigits ds, .minus :: .hash :: List.replicate b .plus] := by
  induction ds with
  | nil =>
    exact splitBodies_sep_proc1 b
  | cons d rest ih =>
    cases rest with
    | nil =>
      cases d with
      | zero =>
        exact splitBodies_cons_nonplus .hash (by decide) _ _ _ (splitBodies_sep_proc1 b)
      | pos k =>
        simp only [emitDigits, HornerDigit.syms, List.cons_append]
        have h := splitBodies_replicate_plus k _ (by intro r hr; cases hr) []
          [.minus :: .hash :: List.replicate b .plus] (splitBodies_sep_proc1 b)
        simp only [List.append_nil] at h
        exact splitBodies_cons_nonplus .hash (by decide) _ _ _ h
      | neg k =>
        simp only [emitDigits, HornerDigit.syms, List.cons_append]
        have h := splitBodies_replicate_minus k _ []
          [.minus :: .hash :: List.replicate b .plus] (splitBodies_sep_proc1 b)
        simp only [List.append_nil] at h
        exact splitBodies_cons_nonplus .hash (by decide) _ _ _ h
    | cons d2 rest2 =>
      have hstart : ∃ tl, emitDigits (d2 :: rest2) = .hash :: tl := by
        cases rest2 with
        | nil => cases d2 <;> exact ⟨_, rfl⟩
        | cons _ _ => cases d2 <;> exact ⟨_, rfl⟩
      rcases hstart with ⟨tl, htl⟩
      cases d with
      | zero =>
        simp only [emitDigits, HornerDigit.syms, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        have h1 := splitBodies_cons_nonplus .right (by decide) _ _ _ ih
        have h2 := splitBodies_cons_nonplus .left (by decide) _ _ _ h1
        exact splitBodies_cons_nonplus .hash (by decide) _ _ _ h2
      | pos k =>
        simp only [emitDigits, HornerDigit.syms, List.cons_append, List.append_assoc]
        have hnd : ∀ r, (emitDigits (d2 :: rest2) ++
            (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus)) ≠ .minus :: r := by
          intro r hr
          rw [htl] at hr
          cases hr
        have h := splitBodies_replicate_plus k _ hnd _ _ ih
        exact splitBodies_cons_nonplus .hash (by decide) _ _ _ h
      | neg k =>
        simp only [emitDigits, HornerDigit.syms, List.cons_append, List.append_assoc]
        have h := splitBodies_replicate_minus k _ _ _ ih
        exact splitBodies_cons_nonplus .hash (by decide) _ _ _ h

private theorem splitBodies_hornerSyms (b init : Nat) (ds : List HornerDigit) :
    splitBodies (hornerSyms b init ds) =
      [List.replicate init .plus ++ emitDigits ds, .minus :: .hash :: List.replicate b .plus] := by
  unfold hornerSyms
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnd : ∀ r, (emitDigits ds ++
      (.plus :: .minus :: .minus :: .hash :: List.replicate b .plus)) ≠ .minus :: r := by
    intro r hr
    cases ds with
    | nil => cases hr
    | cons d rest =>
      cases rest with
      | nil => cases d <;> cases hr
      | cons _ _ => cases d <;> cases hr
  exact splitBodies_replicate_plus init _ hnd _ _ (splitBodies_emitDigits ds b)

private theorem parseBody_replicate_plus (k : Nat) (tail : List Symbol) :
    parseBody (List.replicate k .plus ++ tail) = List.replicate k (.add 1) ++ parseBody tail := by
  induction k with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

private theorem parseBody_replicate_minus (k : Nat) (tail : List Symbol) :
    parseBody (List.replicate k .minus ++ tail) = List.replicate k (.add (-1)) ++ parseBody tail := by
  induction k with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

private theorem parseBody_hash_plus (k : Nat) (hk : 1 ≤ k) (tail : List Symbol) :
    parseBody (.hash :: List.replicate k .plus ++ tail) =
      .staticCall 1 :: List.replicate k (.add 1) ++ parseBody tail := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, List.cons_append]
    change .staticCall 1 :: .add 1 :: parseBody (List.replicate m .plus ++ tail) =
      .staticCall 1 :: .add 1 :: (List.replicate m (.add 1) ++ parseBody tail)
    rw [parseBody_replicate_plus]

private theorem parseBody_hash_minus (k : Nat) (hk : 1 ≤ k) (tail : List Symbol) :
    parseBody (.hash :: List.replicate k .minus ++ tail) =
      .staticCall 1 :: List.replicate k (.add (-1)) ++ parseBody tail := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, List.cons_append]
    change .staticCall 1 :: .add (-1) :: parseBody (List.replicate m .minus ++ tail) =
      .staticCall 1 :: .add (-1) :: (List.replicate m (.add (-1)) ++ parseBody tail)
    rw [parseBody_replicate_minus]

private theorem parseBody_emitDigits (ds : List HornerDigit) (hv : digitsValid ds) :
    parseBody (emitDigits ds) = instrsDigits ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    cases rest with
    | nil =>
      cases d with
      | zero => rfl
      | pos k =>
        simpa [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs] using
          parseBody_hash_plus k hv.1 []
      | neg k =>
        simpa [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs] using
          parseBody_hash_minus k hv.1 []
    | cons d2 rest2 =>
      cases d with
      | zero =>
        simp only [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        change .staticCall 1 :: .move (-1) :: .move 1 :: parseBody (emitDigits (d2 :: rest2)) =
          .staticCall 1 :: .move (-1) :: .move 1 :: instrsDigits (d2 :: rest2)
        rw [ih hv]
      | pos k =>
        simp only [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs, List.cons_append]
        have h := parseBody_hash_plus k hv.1 (emitDigits (d2 :: rest2))
        simp only [List.cons_append] at h
        rw [h, ih hv.2]
      | neg k =>
        simp only [emitDigits, instrsDigits, HornerDigit.syms, HornerDigit.instrs, List.cons_append]
        have h := parseBody_hash_minus k hv.1 (emitDigits (d2 :: rest2))
        simp only [List.cons_append] at h
        rw [h, ih hv.2]

private theorem parseBody_proc1 (b : Nat) (hb : 1 ≤ b) :
    parseBody (.minus :: .hash :: List.replicate b .plus) =
      .add (-1) :: .staticCall 1 :: List.replicate b (.add 1) := by
  have h := parseBody_hash_plus b hb []
  simp only [List.append_nil, parseBody_nil] at h
  change .add (-1) :: parseBody (.hash :: List.replicate b .plus) = _
  rw [h]

private theorem isXMode_hornerSyms (b init : Nat) (hinit : 1 ≤ init) (ds : List HornerDigit) :
    isXMode (hornerSyms b init ds) = false := by
  cases init with
  | zero => omega
  | succ m => simp [hornerSyms, List.replicate_succ, isXMode]

/-! ### Execution correctness of `hornerSyms` -/

private theorem exec_instrsDigits {procs : List Body} {b : Nat}
    (hp1 : getProc? procs 1 = some (.add (-1) :: .staticCall 1 :: List.replicate b (.add 1)))
    (ds : List HornerDigit) (acc out : Nat) (t : Tape) (hacc : t 0 = (acc : Int))
    (heval : evalDigits b acc ds = some out) :
    ∃ t' : Tape, Steps procs ⟨t, 0, instrsDigits ds⟩ ⟨t', 0, []⟩ ∧ t' 0 = (out : Int) := by
  induction ds generalizing acc t with
  | nil =>
    simp [evalDigits] at heval
    subst heval
    exact ⟨t, Steps.refl _ _, hacc⟩
  | cons d rest ih =>
    cases rest with
    | nil =>
      cases d with
      | zero =>
        simp [evalDigits] at heval
        subst heval
        refine ⟨t.set 0 ((b * acc : Nat) : Int), ?_, by simp⟩
        exact Steps.mul_proc_spec hp1 acc t 0 hacc []
      | pos k =>
        simp [evalDigits] at heval
        subst heval
        dsimp only [instrsDigits, HornerDigit.instrs]
        have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc (List.replicate k (.add 1))
        have s2 := Steps.add_ones procs k (t.set 0 ((b * acc : Nat) : Int)) 0 []
        simp only [List.append_nil] at s2
        refine ⟨(t.set 0 ((b * acc : Nat) : Int)).add 0 (k : Int), s1.trans s2, by simp⟩
      | neg k =>
        simp only [evalDigits] at heval
        split at heval
        · rename_i hle
          injection heval with heq
          subst heq
          dsimp only [instrsDigits, HornerDigit.instrs]
          have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc (List.replicate k (.add (-1)))
          have s2 := Steps.sub_ones procs k (t.set 0 ((b * acc : Nat) : Int)) 0 []
          simp only [List.append_nil] at s2
          refine ⟨(t.set 0 ((b * acc : Nat) : Int)).add 0 (-(k : Int)), s1.trans s2, ?_⟩
          simp only [Tape.add_self, Tape.set_self]
          omega
        · contradiction
    | cons d2 rest2 =>
      cases d with
      | zero =>
        simp only [evalDigits] at heval
        dsimp only [instrsDigits, HornerDigit.instrs, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc
          (.move (-1) :: .move 1 :: instrsDigits (d2 :: rest2))
        let t1 := t.set 0 ((b * acc : Nat) : Int)
        have s2 : Steps procs ⟨t1, 0, .move (-1) :: .move 1 :: instrsDigits (d2 :: rest2)⟩
            ⟨t1, 0, instrsDigits (d2 :: rest2)⟩ := by
          apply Steps.trans (Steps.move_step t1 0 (-1) _)
          have sm := Steps.move_step (procs := procs) t1 (0 + (-1)) 1 (instrsDigits (d2 :: rest2))
          have h0 : (0 : Int) + (-1) + 1 = 0 := by omega
          rw [h0] at sm
          exact sm
        rcases ih (b * acc) t1 (by simp [t1]) heval with ⟨t', hsteps, hout⟩
        exact ⟨t', s1.trans (s2.trans hsteps), hout⟩
      | pos k =>
        simp only [evalDigits] at heval
        dsimp only [instrsDigits, HornerDigit.instrs, List.cons_append]
        have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc
          (List.replicate k (.add 1) ++ instrsDigits (d2 :: rest2))
        let t1 := t.set 0 ((b * acc : Nat) : Int)
        have s2 := Steps.add_ones procs k t1 0 (instrsDigits (d2 :: rest2))
        let t2 := t1.add 0 (k : Int)
        rcases ih (b * acc + k) t2 (by simp [t2, t1]) heval with ⟨t', hsteps, hout⟩
        exact ⟨t', s1.trans (s2.trans hsteps), hout⟩
      | neg k =>
        simp only [evalDigits] at heval
        split at heval
        · rename_i hle
          dsimp only [instrsDigits, HornerDigit.instrs, List.cons_append]
          have s1 := Steps.mul_proc_spec hp1 acc t 0 hacc
            (List.replicate k (.add (-1)) ++ instrsDigits (d2 :: rest2))
          let t1 := t.set 0 ((b * acc : Nat) : Int)
          have s2 := Steps.sub_ones procs k t1 0 (instrsDigits (d2 :: rest2))
          let t2 := t1.add 0 (-(k : Int))
          have ht2 : t2 0 = ((b * acc - k : Nat) : Int) := by
            simp only [t2, t1, Tape.add_self, Tape.set_self]
            omega
          rcases ih (b * acc - k) t2 ht2 heval with ⟨t', hsteps, hout⟩
          exact ⟨t', s1.trans (s2.trans hsteps), hout⟩
        · contradiction

/-- Master verification theorem for balanced-Horner programs:
    Any valid `(b, init, ds)` with `1 ≤ b`, `1 ≤ init`, and `evalDigits b init ds = some z`
    yields an exact iPromo witness of length `init + digitsLen ds + 4 + b` returning `z`. -/
theorem horner_exact_witness (b init z : Nat) (ds : List HornerDigit)
    (hb : 1 ≤ b) (hinit : 1 ≤ init) (hv : digitsValid ds)
    (heval : evalDigits b init ds = some z) :
    ExactWitness (init + digitsLen ds + 4 + b) (z : Int) := by
  let syms := hornerSyms b init ds
  let src := renderSymbols syms
  have hfilt : filterSymbols src = syms := filterSymbols_renderSymbols syms
  have hx : isXMode syms = false := isXMode_hornerSyms b init hinit ds
  have hsplit : splitBodies syms =
      [List.replicate init .plus ++ emitDigits ds, .minus :: .hash :: List.replicate b .plus] :=
    splitBodies_hornerSyms b init ds
  have hp0 : parseBody (List.replicate init .plus ++ emitDigits ds) =
      List.replicate init (.add 1) ++ instrsDigits ds := by
    rw [parseBody_replicate_plus, parseBody_emitDigits ds hv]
  have hp1 : parseBody (.minus :: .hash :: List.replicate b .plus) =
      .add (-1) :: .staticCall 1 :: List.replicate b (.add 1) :=
    parseBody_proc1 b hb
  let body0 : Body := List.replicate init (.add 1) ++ instrsDigits ds
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate b (.add 1)
  have hdec : decode src = ⟨false, [body0, body1]⟩ := by
    unfold decode decodeSymbols
    rw [hfilt, hx, hsplit]
    simp [hp0, hp1, body0, body1]
  refine ⟨src, ?_, ?_, haltsWith_of_decode hdec ?_⟩
  · unfold isIPromo
    rw [hdec]
    rfl
  · unfold progLen
    rw [hfilt]
    exact hornerSyms_length b init ds
  · unfold initConfig getProc?
    simp only [List.getElem?_cons_zero, Option.getD_some, Tape.init, Bool.false_eq_true, ↓reduceIte]
    have s1 := Steps.add_ones [body0, body1] init Tape.zero 0 (instrsDigits ds)
    have hproc1 : getProc? [body0, body1] 1 = some body1 := rfl
    rcases exec_instrsDigits hproc1 ds init z (Tape.zero.add 0 (init : Int))
      (by simp [Tape.zero]) heval with ⟨t', s2, hout⟩
    exact ⟨⟨t', 0, []⟩, s1.trans s2, rfl, hout⟩

/-! ## Structurally Recursive Balanced-Horner Generator (fast in kernel!) -/

/-- Fuel-bounded structurally recursive balanced base-`b` decomposition. -/
def balancedDecompGo (b : Nat) : Nat → Nat → List HornerDigit → Nat × List HornerDigit
  | 0, x, acc => (x, acc)
  | fuel + 1, x, acc =>
    if 2 ≤ b && b / 2 + 1 < x then
      let rem := x % b
      if 2 * rem ≤ b then
        if rem = 0 then
          balancedDecompGo b fuel (x / b) (.zero :: acc)
        else
          balancedDecompGo b fuel (x / b) (.pos rem :: acc)
      else
        balancedDecompGo b fuel (x / b + 1) (.neg (b - rem) :: acc)
    else
      (x, acc)

/-- Balanced base-`b` decomposition with fuel `n` (always terminates before fuel runs out,
    and reduces fast in the kernel since recursion stops after `O(log_b n)` steps). -/
def balancedDecomp (b n : Nat) : Nat × List HornerDigit :=
  balancedDecompGo b n n []

theorem balancedDecompGo_spec (b : Nat) (hb : 2 ≤ b) :
    ∀ (fuel x : Nat) (acc : List HornerDigit) (out : Nat),
      1 ≤ x → digitsValid acc → evalDigits b x acc = some out →
      let res := balancedDecompGo b fuel x acc
      1 ≤ res.1 ∧ digitsValid res.2 ∧ evalDigits b res.1 res.2 = some out := by
  intro fuel
  induction fuel with
  | zero =>
    intro x acc out hx hacc heval
    exact ⟨hx, hacc, heval⟩
  | succ f ih =>
    intro x acc out hx hacc heval
    dsimp only [balancedDecompGo]
    split
    · rename_i hcondb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcondb
      split
      · rename_i hle
        have hbx : b ≤ x := by
          apply Nat.le_of_not_lt
          intro hlt
          have hmod : x % b = x := Nat.mod_eq_of_lt hlt
          omega
        have hdivpos : 1 ≤ x / b := Nat.div_pos hbx (by omega)
        split
        · rename_i hrem0
          have heq : b * (x / b) = x := by
            have := Nat.div_add_mod x b
            omega
          exact ih (x / b) (.zero :: acc) out hdivpos hacc (by simp [evalDigits, heq, heval])
        · rename_i hremne0
          have hrempos : 1 ≤ x % b := by omega
          have heq : b * (x / b) + x % b = x := Nat.div_add_mod x b
          exact ih (x / b) (.pos (x % b) :: acc) out hdivpos ⟨hrempos, hacc⟩
            (by simp [evalDigits, heq, heval])
      · rename_i hgt
        have hrem_lt : x % b < b := Nat.mod_lt x (by omega)
        have hdpos : 1 ≤ b - x % b := by omega
        have hmul1 : b * (x / b + 1) = b * (x / b) + b := by
          rw [Nat.mul_add, Nat.mul_one]
        have hdm : b * (x / b) + x % b = x := Nat.div_add_mod x b
        have hle_sub : b - x % b ≤ b * (x / b + 1) := by
          rw [hmul1]
          omega
        have heq : b * (x / b + 1) - (b - x % b) = x := by
          rw [hmul1]
          omega
        exact ih (x / b + 1) (.neg (b - x % b) :: acc) out (Nat.succ_pos _) ⟨hdpos, hacc⟩
          (by simp [evalDigits, hle_sub, heq, heval])
    · exact ⟨hx, hacc, heval⟩

theorem balancedDecomp_kiLe (b n : Nat) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    let res := balancedDecomp b n
    KiLe (n : Int) (res.1 + digitsLen res.2 + 4 + b) := by
  dsimp only [balancedDecomp]
  have ⟨hinit, hv, heval⟩ := balancedDecompGo_spec b hb n n [] n hn trivial rfl
  exact (horner_exact_witness b (balancedDecompGo b n n []).1 n
    (balancedDecompGo b n n []).2 (by omega) hinit hv heval).toKiLe

/-- Length achieved by balanced base-`b` Horner encoding of `n` (valid for `b ≥ 2`, `n ≥ 1`). -/
def balancedLen (b n : Nat) : Nat :=
  let res := balancedDecomp b n
  res.1 + digitsLen res.2 + 4 + b

/-- Best verified upper bound across unary `+^n` and balanced bases `b ∈ {2..9}`. -/
def bestBalancedLen (n : Nat) : Nat :=
  if n = 0 then 0
  else
    [2, 3, 4, 5, 6, 7, 8, 9].foldl (fun acc b => min acc (balancedLen b n)) n

/-- Helper: `KiLe` is monotone in the length bound. -/
theorem kiLe_mono {z : Int} {n m : Nat} (hle : n ≤ m) (h : KiLe z n) : KiLe z m := by
  rcases h with ⟨src, hi, hl, hh⟩
  exact ⟨src, hi, Nat.le_trans hl hle, hh⟩

/-- Unary `+^n` certifies `Kᵢ(n) ≤ n` for every `n : Nat`. -/
theorem unary_kiLe (n : Nat) : KiLe (n : Int) n := by
  have hfilt : ∀ k, filterSymbols (String.ofList (List.replicate k '+')) =
                    List.replicate k Symbol.plus := by
    intro k
    unfold filterSymbols
    rw [String.toList_ofList]
    induction k with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, Symbol.ofChar?, ih]
  have hsplit : ∀ k, splitBodies (List.replicate k Symbol.plus) =
                     [List.replicate k Symbol.plus] := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      cases j with
      | zero => rfl
      | succ m =>
        simp only [List.replicate_succ, splitBodies] at ih ⊢
        rw [ih]
  have hparse : ∀ k, parseBody (List.replicate k Symbol.plus) = List.replicate k (.add 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, ih]
  have hx : isXMode (List.replicate n Symbol.plus) = false := by
    cases n <;> simp [isXMode, List.replicate_succ]
  refine ⟨String.ofList (List.replicate n '+'), ?_, ?_, ?_⟩
  · unfold isIPromo decode decodeSymbols
    rw [hfilt n, hx]
    rfl
  · unfold progLen
    rw [hfilt n, List.length_replicate]
    exact Nat.le_refl n
  · unfold HaltsWith decode decodeSymbols initConfig getProc?
    rw [hfilt n, hsplit n, hx]
    simp only [List.map_cons, List.map_nil, hparse n, List.getElem?_cons_zero, Option.getD_some,
      Tape.init, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨Tape.zero.add 0 (n : Int), 0, []⟩, ?_, rfl, ?_⟩
    · simpa using Steps.add_ones [List.replicate n (.add 1)] n Tape.zero 0 []
    · simp [Tape.zero]

/-- Universal constructive Kolmogorov upper bound: for EVERY `n : Nat`,
    `Kᵢ(n) ≤ bestBalancedLen n`. -/
theorem bestBalancedLen_kiLe (n : Nat) : KiLe (n : Int) (bestBalancedLen n) := by
  unfold bestBalancedLen
  split
  · rename_i h0
    subst h0
    exact exact_0.toKiLe
  · rename_i hne
    have hn : 1 ≤ n := by omega
    have hstep : ∀ (bs : List Nat) (acc : Nat),
        (∀ b ∈ bs, 2 ≤ b) → KiLe (n : Int) acc →
        KiLe (n : Int) (bs.foldl (fun a b => min a (balancedLen b n)) acc) := by
      intro bs
      induction bs with
      | nil => intro acc _ hacc; exact hacc
      | cons b rest ih =>
        intro acc hge hacc
        simp only [List.foldl_cons]
        apply ih
        · intro b' hb'
          exact hge b' (List.mem_cons_of_mem b hb')
        · by_cases hle : acc ≤ balancedLen b n
          · rw [Nat.min_eq_left hle]; exact hacc
          · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
            exact balancedDecomp_kiLe b n (hge b (List.mem_cons_self ..)) hn
    apply hstep [2, 3, 4, 5, 6, 7, 8, 9] n
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · exact unary_kiLe n

/-- Fast balanced-fuel length check (`fuel = 8`, sufficient for all `n ≤ 10000` in bases 4, 5, 6). -/
def balancedLen8 (b n : Nat) : Nat :=
  let res := balancedDecompGo b 8 n []
  res.1 + digitsLen res.2 + 4 + b

theorem balancedLen8_kiLe (b n : Nat) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    KiLe (n : Int) (balancedLen8 b n) := by
  unfold balancedLen8
  have ⟨hinit, hv, heval⟩ := balancedDecompGo_spec b hb 8 n [] n hn trivial rfl
  exact (horner_exact_witness b (balancedDecompGo b 8 n []).1 n
    (balancedDecompGo b 8 n []).2 (by omega) hinit hv heval).toKiLe

/-- Four explicit base-4 Horner witnesses of length 25 covering the only four integers
    in `0..10000` where greedy `balancedLen8` over bases `3..9` outputs 26. -/
theorem ki_8317_le_25 : KiLe 8317 25 :=
  (horner_exact_witness 4 2 8317 [.zero, .pos 1, .neg 2, .zero, .neg 1, .pos 1]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem ki_8342_le_25 : KiLe 8342 25 :=
  (horner_exact_witness 4 2 8342 [.zero, .pos 1, .neg 2, .pos 1, .pos 1, .pos 2]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem ki_8426_le_25 : KiLe 8426 25 :=
  (horner_exact_witness 4 2 8426 [.zero, .pos 1, .zero, .neg 1, .neg 1, .neg 2]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

theorem ki_8434_le_25 : KiLe 8434 25 :=
  (horner_exact_witness 4 2 8434 [.zero, .pos 1, .zero, .neg 1, .pos 1, .neg 2]
    (by omega) (by omega) (by simp [digitsValid]) (by decide)).toKiLe

/-- Short-circuit check for `Kᵢ(n) ≤ 25` across unary, balanced Horner bases `5, 4, 6, 3, 7, 8, 9`,
    and the 4 explicit base-4 witnesses above. -/
def checkLe25Fast (n : Nat) : Bool :=
  (n ≤ 25) || (balancedLen8 5 n ≤ 25) || (balancedLen8 4 n ≤ 25) || (balancedLen8 6 n ≤ 25) ||
  (balancedLen8 3 n ≤ 25) || (balancedLen8 7 n ≤ 25) || (balancedLen8 8 n ≤ 25) ||
  (balancedLen8 9 n ≤ 25) || (n == 8317) || (n == 8342) || (n == 8426) || (n == 8434)

theorem checkLe25Fast_sound (n : Nat) (h : checkLe25Fast n = true) : KiLe (n : Int) 25 := by
  unfold checkLe25Fast at h
  by_cases h0 : n = 0
  · subst h0
    exact kiLe_mono (by omega) exact_0.toKiLe
  · have hn : 1 ≤ n := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ((((((((((h1 | h5) | h4) | h6) | h3) | h7) | h8) | h9) | he1) | he2) | he3) | he4
    · exact kiLe_mono h1 (unary_kiLe n)
    · exact kiLe_mono h5 (balancedLen8_kiLe 5 n (by omega) hn)
    · exact kiLe_mono h4 (balancedLen8_kiLe 4 n (by omega) hn)
    · exact kiLe_mono h6 (balancedLen8_kiLe 6 n (by omega) hn)
    · exact kiLe_mono h3 (balancedLen8_kiLe 3 n (by omega) hn)
    · exact kiLe_mono h7 (balancedLen8_kiLe 7 n (by omega) hn)
    · exact kiLe_mono h8 (balancedLen8_kiLe 8 n (by omega) hn)
    · exact kiLe_mono h9 (balancedLen8_kiLe 9 n (by omega) hn)
    · subst he1; exact ki_8317_le_25
    · subst he2; exact ki_8342_le_25
    · subst he3; exact ki_8426_le_25
    · subst he4; exact ki_8434_le_25

/-- Binary-tree range check of `checkLe25Fast z = true` on `[lo, lo + 2^depth)`. -/
private def checkTreeLe25 : Nat → Nat → Bool
  | 0, lo => checkLe25Fast lo
  | d + 1, lo =>
    checkTreeLe25 d lo && checkTreeLe25 d (lo + 2 ^ d)

private theorem checkTreeLe25_sound :
    ∀ (d lo : Nat), checkTreeLe25 d lo = true →
      ∀ z, lo ≤ z → z < lo + 2 ^ d → checkLe25Fast z = true := by
  intro d
  induction d with
  | zero =>
    intro lo h z hlo hhi
    have heq : z = lo := by omega
    subst heq
    simpa [checkTreeLe25] using h
  | succ k ih =>
    intro lo h z hlo hhi
    simp only [checkTreeLe25, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    by_cases hmid : z < lo + 2 ^ k
    · exact ih lo h.1 z hlo hmid
    · exact ih (lo + 2 ^ k) h.2 z (by omega) (by omega)

-- Check [0, 10240) in ten fast 1024-element blocks (each finishes well within default heartbeats).
private theorem block25_0 : checkTreeLe25 10 0 = true := by decide
private theorem block25_1 : checkTreeLe25 10 1024 = true := by decide
private theorem block25_2 : checkTreeLe25 10 2048 = true := by decide
private theorem block25_3 : checkTreeLe25 10 3072 = true := by decide
private theorem block25_4 : checkTreeLe25 10 4096 = true := by decide
private theorem block25_5 : checkTreeLe25 10 5120 = true := by decide
private theorem block25_6 : checkTreeLe25 10 6144 = true := by decide
private theorem block25_7 : checkTreeLe25 10 7168 = true := by decide
private theorem block25_8 : checkTreeLe25 10 8192 = true := by decide
private theorem block25_9 : checkTreeLe25 10 9216 = true := by decide

/-- Uniform certified Kolmogorov complexity upper bound across the entire `bounds/kolmogorov.tsv`
    range: every integer `0 ≤ z ≤ 10000` is produced by an iPromo program of length ≤ 25. -/
theorem ki_le_25_for_all_upto_10000 :
    ∀ z : Nat, z ≤ 10000 → KiLe (z : Int) 25 := by
  intro z hz
  apply checkLe25Fast_sound z
  by_cases c0 : z < 1024
  · exact checkTreeLe25_sound 10 0 block25_0 z (by omega) c0
  · by_cases c1 : z < 2048
    · exact checkTreeLe25_sound 10 1024 block25_1 z (by omega) c1
    · by_cases c2 : z < 3072
      · exact checkTreeLe25_sound 10 2048 block25_2 z (by omega) c2
      · by_cases c3 : z < 4096
        · exact checkTreeLe25_sound 10 3072 block25_3 z (by omega) c3
        · by_cases c4 : z < 5120
          · exact checkTreeLe25_sound 10 4096 block25_4 z (by omega) c4
          · by_cases c5 : z < 6144
            · exact checkTreeLe25_sound 10 5120 block25_5 z (by omega) c5
            · by_cases c6 : z < 7168
              · exact checkTreeLe25_sound 10 6144 block25_6 z (by omega) c6
              · by_cases c7 : z < 8192
                · exact checkTreeLe25_sound 10 7168 block25_7 z (by omega) c7
                · by_cases c8 : z < 9216
                  · exact checkTreeLe25_sound 10 8192 block25_8 z (by omega) c8
                  · exact checkTreeLe25_sound 10 9216 block25_9 z (by omega) (by omega)

/-- Corollary: `Kᵢ(z) ≤ 26` for all `0 ≤ z ≤ 10000`. -/
theorem ki_le_26_for_all_upto_10000 :
    ∀ z : Nat, z ≤ 10000 → KiLe (z : Int) 26 :=
  fun z hz => kiLe_mono (by omega) (ki_le_25_for_all_upto_10000 z hz)

end Promo.Kolmogorov
