import Promo.DriftGrowth
import Promo.HyperGrowth
import Promo.NestedGrowth
import Promo.Selector
import Promo.SmallRecords

namespace Promo.Bounds

/-!
# Certified Busy Beaver Lower Bounds for Promo v1 (`n = 0..22`)

Each row `(n, z)` of `certifiedBusyBeaverTable` has an exact length-`n` iPromo
witness returning `z`. This implies `iBB(n) ≥ z` and `Kᵢ(z) ≤ n`.

Lengths 15 and 16 use the family from `Promo.DriftRecords`. Lengths 17 through 22
use the family from `Promo.NestedRecords`, with a second dynamic dispatch from length 20.
-/

open Steps

/-- Helper to discharge `HaltsWith src 0 out` from an explicit decoded program. -/
theorem haltsWith_of_decode {src : String} {p : Program} {out : Int}
    (hdec : decode src = p)
    (hrun : ∃ c : Config, Steps p.procs (initConfig p 0) c ∧ c.pending = [] ∧ c.tape c.head = out) :
    HaltsWith src 0 out := by
  unfold HaltsWith
  rw [hdec]
  exact hrun

/-! ## Trivial `+^n` witnesses (`n = 0..9`) -/

private theorem plus_repeat_halts (n : Nat) :
    ExactWitness n (n : Int) := by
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
  · unfold HaltsWith decode decodeSymbols initConfig getProc?
    rw [hfilt n, hsplit n, hx]
    simp only [List.map_cons, List.map_nil, hparse n, List.getElem?_cons_zero, Option.getD_some,
      Tape.init, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨Tape.zero.add 0 (n : Int), 0, []⟩, ?_, rfl, ?_⟩
    · simpa using Steps.add_ones [List.replicate n (.add 1)] n Tape.zero 0 []
    · simp [Tape.zero]

theorem exact_0 : ExactWitness 0 0 := plus_repeat_halts 0
theorem exact_1 : ExactWitness 1 1 := plus_repeat_halts 1
theorem exact_2 : ExactWitness 2 2 := plus_repeat_halts 2
theorem exact_3 : ExactWitness 3 3 := plus_repeat_halts 3
theorem exact_4 : ExactWitness 4 4 := plus_repeat_halts 4
theorem exact_5 : ExactWitness 5 5 := plus_repeat_halts 5
theorem exact_6 : ExactWitness 6 6 := plus_repeat_halts 6
theorem exact_7 : ExactWitness 7 7 := plus_repeat_halts 7
theorem exact_8 : ExactWitness 8 8 := plus_repeat_halts 8
theorem exact_9 : ExactWitness 9 9 := plus_repeat_halts 9

/-! ## Self-calling `>+<@> +^k` (`n = 10, 11`, beating provisional bounds) -/

private theorem selfCall_add_run (k : Nat) :
    let body : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ List.replicate k (.add 1)
    let procs : List Body := [body]
    ∃ t : Tape, Steps procs ⟨Tape.zero, 0, body⟩ ⟨t, 2, []⟩ ∧ t 2 = (2 * k + 1 : Int) := by
  intro body procs
  have h1 : Steps procs ⟨Tape.zero, 0, body⟩
      ⟨(Tape.zero.add 1 1), 0, .dynCall 1 :: .move 1 :: List.replicate k (.add 1)⟩ := by
    dsimp only [body, List.cons_append]
    apply Steps.trans (Steps.move_step _ 0 1 _)
    apply Steps.trans (Steps.add_step _ 1 1 _)
    apply Steps.trans (Steps.move_step _ 1 (-1) _)
    exact Steps.refl _ _
  let t1 := Tape.zero.add 1 1
  have h2 : Steps procs ⟨t1, 0, .dynCall 1 :: .move 1 :: List.replicate k (.add 1)⟩
      ⟨t1, 1, body ++ .schedMove 1 :: .move 1 :: List.replicate k (.add 1)⟩ := by
    apply Steps.dynCall_enter (k := 0)
    · simp [t1, Tape.zero]
    · simp [t1, Tape.zero]
    · rfl
  let t2 := t1.add 2 1
  let outerRest : List Instr := .schedMove 1 :: .move 1 :: List.replicate k (.add 1)
  have h3 : Steps procs ⟨t1, 1, body ++ outerRest⟩
      ⟨t2, 1, .dynCall 1 :: .move 1 :: List.replicate k (.add 1) ++ outerRest⟩ := by
    dsimp only [body]
    simp only [List.cons_append, List.append_assoc]
    apply Steps.trans (Steps.move_step t1 1 1 _)
    apply Steps.trans (Steps.add_step t1 2 1 _)
    apply Steps.trans (Steps.move_step t2 2 (-1) _)
    exact Steps.refl _ _
  have h4 : Steps procs ⟨t2, 1, .dynCall 1 :: .move 1 :: List.replicate k (.add 1) ++ outerRest⟩
      ⟨t2, 2, .schedMove 1 :: .move 1 :: List.replicate k (.add 1) ++ outerRest⟩ := by
    apply Steps.dynCall_skip_absent (k := 1)
    · simp [t2, t1, Tape.zero]
    · rfl
  let t3 := t2.add 2 (k : Int)
  have h5 : Steps procs ⟨t2, 2, .schedMove 1 :: .move 1 :: List.replicate k (.add 1) ++ outerRest⟩
      ⟨t3, 2, outerRest⟩ := by
    apply Steps.trans (Steps.schedMove_step t2 2 1 _)
    apply Steps.trans (Steps.move_step t2 1 1 _)
    exact Steps.add_ones procs k t2 2 outerRest
  let t4 := t3.add 2 (k : Int)
  have h6 : Steps procs ⟨t3, 2, outerRest⟩ ⟨t4, 2, []⟩ := by
    dsimp only [outerRest]
    apply Steps.trans (Steps.schedMove_step t3 2 1 _)
    apply Steps.trans (Steps.move_step t3 1 1 _)
    simpa using Steps.add_ones procs k t3 2 []
  refine ⟨t4, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))), ?_⟩
  simp [t4, t3, t2, t1, Tape.zero]
  omega

theorem exact_10_improved : ExactWitness 10 11 := by
  let body : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ List.replicate 5 (.add 1)
  have hdec : decode ">+<@>+++++" = ⟨false, [body]⟩ := by decide
  refine ⟨">+<@>+++++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases selfCall_add_run 5 with ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 2, []⟩, hsteps, rfl, by simpa using hval⟩

theorem exact_11_improved : ExactWitness 11 13 := by
  let body : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ List.replicate 6 (.add 1)
  have hdec : decode ">+<@>++++++" = ⟨false, [body]⟩ := by decide
  refine ⟨">+<@>++++++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases selfCall_add_run 6 with ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 2, []⟩, hsteps, rfl, by simpa using hval⟩

/-! ## Exact witnesses for `n = 12, 13, 14` (`++#+#+--#+++`, `+#+#+#+--#+++`, `+#+#+#+--#++++`) -/

theorem exact_12 : ExactWitness 12 21 := by
  let body0 : Body := [.add 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 3 (.add 1)
  let procs : List Body := [body0, body1]
  have hdec : decode "++#+#+--#+++" = ⟨false, procs⟩ := by decide
  refine ⟨"++#+#+--#+++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  have hp1 : getProc? procs 1 = some body1 := rfl
  have s1 : Steps procs ⟨Tape.zero, 0, body0⟩
      ⟨((Tape.zero.add 0 1).add 0 1), 0, [.staticCall 1, .add 1, .staticCall 1]⟩ :=
    (Steps.add_step _ 0 1 _).trans (Steps.add_step _ 0 1 _)
  let t1 := (Tape.zero.add 0 1).add 0 1
  have s2 := Steps.mul_proc_spec hp1 2 t1 0 (by simp [t1, Tape.zero]) [.add 1, .staticCall 1]
  let t2 := t1.set 0 ((3 * 2 : Nat) : Int)
  have s3 := Steps.add_step (procs := procs) t2 0 1 [.staticCall 1]
  let t3 := t2.add 0 1
  have s4 := Steps.mul_proc_spec hp1 7 t3 0 (by simp [t3, t2]) []
  refine ⟨⟨t3.set 0 ((3 * 7 : Nat) : Int), 0, []⟩, s1.trans (s2.trans (s3.trans s4)), rfl, by simp⟩

private theorem mul3_chain_spec (m : Nat) :
    let body0 : Body := [.add 1, .staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
    let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate m (.add 1)
    let procs : List Body := [body0, body1]
    ∃ t : Tape, Steps procs ⟨Tape.zero, 0, body0⟩ ⟨t, 0, []⟩ ∧
      t 0 = ((m * (m * (m + 1) + 1) : Nat) : Int) := by
  intro body0 body1 procs
  have hp1 : getProc? procs 1 = some body1 := rfl
  have s1 := Steps.add_step (procs := procs) Tape.zero 0 1
    [.staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let t1 := Tape.zero.add 0 1
  have s2 := Steps.mul_proc_spec hp1 1 t1 0 (by simp [t1, Tape.zero])
    [.add 1, .staticCall 1, .add 1, .staticCall 1]
  let t2 := t1.set 0 ((m * 1 : Nat) : Int)
  have s3 := Steps.add_step (procs := procs) t2 0 1 [.staticCall 1, .add 1, .staticCall 1]
  let t3 := t2.add 0 1
  have s4 := Steps.mul_proc_spec hp1 (m + 1) t3 0 (by simp [t3, t2]) [.add 1, .staticCall 1]
  let t4 := t3.set 0 ((m * (m + 1) : Nat) : Int)
  have s5 := Steps.add_step (procs := procs) t4 0 1 [.staticCall 1]
  let t5 := t4.add 0 1
  have s6 := Steps.mul_proc_spec hp1 (m * (m + 1) + 1) t5 0 (by simp [t5, t4]) []
  refine ⟨t5.set 0 ((m * (m * (m + 1) + 1) : Nat) : Int),
    s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))), by simp⟩

theorem exact_13 : ExactWitness 13 39 := by
  let body0 : Body := [.add 1, .staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 3 (.add 1)
  have hdec : decode "+#+#+#+--#+++" = ⟨false, [body0, body1]⟩ := by decide
  refine ⟨"+#+#+#+--#+++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases mul3_chain_spec 3 with ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 0, []⟩, hsteps, rfl, hval⟩

theorem exact_14 : ExactWitness 14 84 := by
  let body0 : Body := [.add 1, .staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 4 (.add 1)
  have hdec : decode "+#+#+#+--#++++" = ⟨false, [body0, body1]⟩ := by decide
  refine ⟨"+#+#+#+--#++++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases mul3_chain_spec 4 with ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 0, []⟩, hsteps, rfl, hval⟩

/-! ## Improved witnesses for `n = 15..19` (`>+<@>#+#+--# +^m` and `>+<@>#+#+#+--# +^m`) -/

private theorem selfCall_with_mul_suffix (m : Nat) (suf : Body) (f : Nat → Nat)
    (hsuf : ∀ (x : Nat) (t : Tape) (rest : List Instr),
      t 2 = (x : Int) →
      Steps [[.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf,
             .add (-1) :: .staticCall 1 :: List.replicate m (.add 1)]
        ⟨t, 2, suf ++ rest⟩ ⟨t.set 2 ((f x : Nat) : Int), 2, rest⟩) :
    let body0 : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf
    let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate m (.add 1)
    let procs : List Body := [body0, body1]
    ∃ t : Tape, Steps procs ⟨Tape.zero, 0, body0⟩ ⟨t, 2, []⟩ ∧
      t 2 = ((f (f m) : Nat) : Int) := by
  intro body0 body1 procs
  have hp0 : getProc? procs 0 = some body0 := rfl
  have hp1 : getProc? procs 1 = some body1 := rfl
  have h1 : Steps procs ⟨Tape.zero, 0, body0⟩
      ⟨Tape.zero.add 1 1, 0, .dynCall 1 :: .move 1 :: suf⟩ := by
    dsimp only [body0, List.cons_append]
    exact (Steps.move_step _ 0 1 _).trans ((Steps.add_step _ 1 1 _).trans (Steps.move_step _ 1 (-1) _))
  let t1 := Tape.zero.add 1 1
  let outerRest : List Instr := .schedMove 1 :: .move 1 :: suf
  have h2 : Steps procs ⟨t1, 0, .dynCall 1 :: .move 1 :: suf⟩ ⟨t1, 1, body0 ++ outerRest⟩ := by
    apply Steps.dynCall_enter (k := 0)
    · simp [t1, Tape.zero]
    · simp [t1, Tape.zero]
    · exact hp0
  let t2 := t1.add 2 1
  have h3 : Steps procs ⟨t1, 1, body0 ++ outerRest⟩
      ⟨t2, 1, .dynCall 1 :: .move 1 :: suf ++ outerRest⟩ := by
    dsimp only [body0]
    simp only [List.cons_append, List.append_assoc]
    exact (Steps.move_step t1 1 1 _).trans ((Steps.add_step t1 2 1 _).trans (Steps.move_step t2 2 (-1) _))
  let innerRest : List Instr := .schedMove 1 :: .move 1 :: suf ++ outerRest
  have h4 : Steps procs ⟨t2, 1, .dynCall 1 :: .move 1 :: suf ++ outerRest⟩
      ⟨t2, 2, body1 ++ innerRest⟩ := by
    apply Steps.dynCall_enter (k := 1)
    · simp [t2, t1, Tape.zero]
    · simp [t2, t1, Tape.zero]
    · exact hp1
  have h5 : Steps procs ⟨t2, 2, body1 ++ innerRest⟩
      ⟨t2.set 2 (m : Int), 2, innerRest⟩ := by
    dsimp only [body1]
    simp only [List.cons_append]
    apply Steps.trans (Steps.add_step t2 2 (-1) _)
    have hz : (t2.add 2 (-1)) 2 = 0 := by simp [t2, t1, Tape.zero]
    apply Steps.trans (Steps.staticCall_skip_zero _ 2 1 _ hz)
    apply Steps.trans (Steps.add_ones procs m _ 2 innerRest)
    have ht : ((t2.add 2 (-1)).add 2 (m : Int)) = t2.set 2 (m : Int) := by
      rw [Tape.add_add_self, Tape.add_eq_set]
      have hv : t2 2 + (-1 + (m : Int)) = (m : Int) := by simp [t2, t1, Tape.zero]; omega
      rw [hv]
    rw [ht]
    exact Steps.refl _ _
  let t3 := t2.set 2 (m : Int)
  have h6 : Steps procs ⟨t3, 2, innerRest⟩ ⟨t3.set 2 ((f m : Nat) : Int), 2, outerRest⟩ := by
    dsimp only [innerRest]
    apply Steps.trans (Steps.schedMove_step t3 2 1 _)
    apply Steps.trans (Steps.move_step t3 1 1 _)
    exact hsuf m t3 outerRest (by simp [t3])
  let t4 := t3.set 2 ((f m : Nat) : Int)
  have h7 : Steps procs ⟨t4, 2, outerRest⟩ ⟨t4.set 2 ((f (f m) : Nat) : Int), 2, []⟩ := by
    dsimp only [outerRest]
    apply Steps.trans (Steps.schedMove_step t4 2 1 _)
    apply Steps.trans (Steps.move_step t4 1 1 _)
    have hs := hsuf (f m) t4 [] (by simp [t4])
    rw [List.append_nil] at hs
    exact hs
  refine ⟨t4.set 2 ((f (f m) : Nat) : Int),
    h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))))), by simp⟩

private theorem suf_hash_plus_hash (m : Nat) :
    let suf : Body := [.staticCall 1, .add 1, .staticCall 1]
    let procs : List Body :=
      [[.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf,
       .add (-1) :: .staticCall 1 :: List.replicate m (.add 1)]
    ∀ (x : Nat) (t : Tape) (rest : List Instr), t 2 = (x : Int) →
      Steps procs ⟨t, 2, suf ++ rest⟩ ⟨t.set 2 ((m * (m * x + 1) : Nat) : Int), 2, rest⟩ := by
  intro suf procs x t rest hx
  have hp1 : getProc? procs 1 = some (.add (-1) :: .staticCall 1 :: List.replicate m (.add 1)) := rfl
  dsimp only [suf, List.cons_append, List.nil_append]
  apply Steps.trans (Steps.mul_proc_spec hp1 x t 2 hx (.add 1 :: .staticCall 1 :: rest))
  apply Steps.trans (Steps.add_step _ 2 1 (.staticCall 1 :: rest))
  have hx2 : ((t.set 2 ((m * x : Nat) : Int)).add 2 1) 2 = ((m * x + 1 : Nat) : Int) := by simp
  apply Steps.trans (Steps.mul_proc_spec hp1 (m * x + 1) _ 2 hx2 rest)
  have ht : (((t.set 2 ((m * x : Nat) : Int)).add 2 1).set 2 ((m * (m * x + 1) : Nat) : Int)) =
            t.set 2 ((m * (m * x + 1) : Nat) : Int) := by
    simp [Tape.add_eq_set, Tape.set_set_self]
  rw [ht]
  exact Steps.refl _ _

private theorem suf_hash_plus_hash_plus_hash (m : Nat) :
    let suf : Body := [.staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
    let procs : List Body :=
      [[.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf,
       .add (-1) :: .staticCall 1 :: List.replicate m (.add 1)]
    ∀ (x : Nat) (t : Tape) (rest : List Instr), t 2 = (x : Int) →
      Steps procs ⟨t, 2, suf ++ rest⟩
        ⟨t.set 2 ((m * (m * (m * x + 1) + 1) : Nat) : Int), 2, rest⟩ := by
  intro suf procs x t rest hx
  have hp1 : getProc? procs 1 = some (.add (-1) :: .staticCall 1 :: List.replicate m (.add 1)) := rfl
  dsimp only [suf, List.cons_append, List.nil_append]
  apply Steps.trans (Steps.mul_proc_spec hp1 x t 2 hx
    (.add 1 :: .staticCall 1 :: .add 1 :: .staticCall 1 :: rest))
  apply Steps.trans (Steps.add_step _ 2 1 (.staticCall 1 :: .add 1 :: .staticCall 1 :: rest))
  have hx2 : ((t.set 2 ((m * x : Nat) : Int)).add 2 1) 2 = ((m * x + 1 : Nat) : Int) := by simp
  apply Steps.trans (Steps.mul_proc_spec hp1 (m * x + 1) _ 2 hx2 (.add 1 :: .staticCall 1 :: rest))
  apply Steps.trans (Steps.add_step _ 2 1 (.staticCall 1 :: rest))
  have hx3 : ((((t.set 2 ((m * x : Nat) : Int)).add 2 1).set 2
      ((m * (m * x + 1) : Nat) : Int)).add 2 1) 2 = ((m * (m * x + 1) + 1 : Nat) : Int) := by simp
  apply Steps.trans (Steps.mul_proc_spec hp1 (m * (m * x + 1) + 1) _ 2 hx3 rest)
  have ht : (((((t.set 2 ((m * x : Nat) : Int)).add 2 1).set 2
      ((m * (m * x + 1) : Nat) : Int)).add 2 1).set 2
      ((m * (m * (m * x + 1) + 1) : Nat) : Int)) =
      t.set 2 ((m * (m * (m * x + 1) + 1) : Nat) : Int) := by
    simp [Tape.add_eq_set, Tape.set_set_self]
  rw [ht]
  exact Steps.refl _ _

theorem exact_15_improved : ExactWitness 15 273 := by
  let suf : Body := [.staticCall 1, .add 1, .staticCall 1]
  let body0 : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 3 (.add 1)
  have hdec : decode ">+<@>#+#+--#+++" = ⟨false, [body0, body1]⟩ := by decide
  refine ⟨">+<@>#+#+--#+++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases selfCall_with_mul_suffix 3 suf (fun x => 3 * (3 * x + 1)) (suf_hash_plus_hash 3) with
    ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 2, []⟩, hsteps, rfl, hval⟩

theorem exact_16_improved : ExactWitness 16 1092 := by
  let suf : Body := [.staticCall 1, .add 1, .staticCall 1]
  let body0 : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 4 (.add 1)
  have hdec : decode ">+<@>#+#+--#++++" = ⟨false, [body0, body1]⟩ := by decide
  refine ⟨">+<@>#+#+--#++++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases selfCall_with_mul_suffix 4 suf (fun x => 4 * (4 * x + 1)) (suf_hash_plus_hash 4) with
    ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 2, []⟩, hsteps, rfl, hval⟩

theorem exact_17_improved : ExactWitness 17 3255 := by
  let suf : Body := [.staticCall 1, .add 1, .staticCall 1]
  let body0 : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 5 (.add 1)
  have hdec : decode ">+<@>#+#+--#+++++" = ⟨false, [body0, body1]⟩ := by decide
  refine ⟨">+<@>#+#+--#+++++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases selfCall_with_mul_suffix 5 suf (fun x => 5 * (5 * x + 1)) (suf_hash_plus_hash 5) with
    ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 2, []⟩, hsteps, rfl, hval⟩

theorem exact_18_improved : ExactWitness 18 17684 := by
  let suf : Body := [.staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let body0 : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 4 (.add 1)
  have hdec : decode ">+<@>#+#+#+--#++++" = ⟨false, [body0, body1]⟩ := by decide
  refine ⟨">+<@>#+#+#+--#++++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases selfCall_with_mul_suffix 4 suf (fun x => 4 * (4 * (4 * x + 1) + 1))
    (suf_hash_plus_hash_plus_hash 4) with ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 2, []⟩, hsteps, rfl, hval⟩

theorem exact_19_improved : ExactWitness 19 81905 := by
  let suf : Body := [.staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let body0 : Body := [.move 1, .add 1, .move (-1), .dynCall 1, .move 1] ++ suf
  let body1 : Body := .add (-1) :: .staticCall 1 :: List.replicate 5 (.add 1)
  have hdec : decode ">+<@>#+#+#+--#+++++" = ⟨false, [body0, body1]⟩ := by decide
  refine ⟨">+<@>#+#+#+--#+++++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  rcases selfCall_with_mul_suffix 5 suf (fun x => 5 * (5 * (5 * x + 1) + 1))
    (suf_hash_plus_hash_plus_hash 5) with ⟨t, hsteps, hval⟩
  exact ⟨⟨t, 2, []⟩, hsteps, rfl, hval⟩

/-! ## Exponential Busy Beaver witnesses (`n = 20` and `n = 21`: `2^256 - 2`) -/

theorem exact_20 : ExactWitness 20 2391483 := by
  let body0 : Body := [.add 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let body1 : Body := [.add (-1), .staticCall 1, .add 1, .staticCall 2]
  let body2 : Body := .add (-1) :: .staticCall 2 :: List.replicate 3 (.add 1)
  let procs : List Body := [body0, body1, body2]
  have hdec : decode "++#+#+--#+#@+--#@+++" = ⟨false, procs⟩ := by decide
  refine ⟨"++#+#+--#+#@+--#@+++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  have hp1 : getProc? procs 1 = some body1 := rfl
  have hp2 : getProc? procs 2 = some body2 := rfl
  have hmul : ∀ (y : Nat) (t : Tape) (h : Int) (rest : List Instr), t h = (y : Int) →
      Steps procs ⟨t, h, .staticCall 2 :: rest⟩ ⟨t.set h ((3 * y : Nat) : Int), h, rest⟩ :=
    fun y t h rest hy => Steps.mul_proc_spec hp2 y t h hy rest
  have s1 : Steps procs ⟨Tape.zero, 0, body0⟩
      ⟨(Tape.zero.add 0 1).add 0 1, 0, [.staticCall 1, .add 1, .staticCall 1]⟩ :=
    (Steps.add_step _ 0 1 _).trans (Steps.add_step _ 0 1 _)
  let t1 := (Tape.zero.add 0 1).add 0 1
  have s2 := Steps.affine_proc_spec hp1 hmul 2 t1 0 (by simp [t1, Tape.zero]) [.add 1, .staticCall 1]
  let t2 := t1.set 0 ((iterAffine 3 2 : Nat) : Int)
  have s3 := Steps.add_step (procs := procs) t2 0 1 [.staticCall 1]
  let t3 := t2.add 0 1
  have s4 := Steps.affine_proc_spec hp1 hmul 13 t3 0 (by simp [t3, t2, iterAffine]) []
  refine ⟨⟨t3.set 0 ((iterAffine 3 13 : Nat) : Int), 0, []⟩,
    s1.trans (s2.trans (s3.trans s4)), rfl, by simp [iterAffine]⟩

/-- The documented 21-character witness `++#+#+#+--#+#@+--#@++` outputs exactly `2^256 - 2`. -/
def bb21Target : Int :=
  115792089237316195423570985008687907853269984665640564039457584007913129639934

theorem exact_21 : ExactWitness 21 bb21Target := by
  let body0 : Body :=
    [.add 1, .add 1, .staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]
  let body1 : Body := [.add (-1), .staticCall 1, .add 1, .staticCall 2]
  let body2 : Body := .add (-1) :: .staticCall 2 :: List.replicate 2 (.add 1)
  let procs : List Body := [body0, body1, body2]
  have hdec : decode "++#+#+#+--#+#@+--#@++" = ⟨false, procs⟩ := by decide
  refine ⟨"++#+#+#+--#+#@+--#@++", by decide, by decide, haltsWith_of_decode hdec ?_⟩
  have hp1 : getProc? procs 1 = some body1 := rfl
  have hp2 : getProc? procs 2 = some body2 := rfl
  have hmul : ∀ (y : Nat) (t : Tape) (h : Int) (rest : List Instr), t h = (y : Int) →
      Steps procs ⟨t, h, .staticCall 2 :: rest⟩ ⟨t.set h ((2 * y : Nat) : Int), h, rest⟩ :=
    fun y t h rest hy => Steps.mul_proc_spec hp2 y t h hy rest
  have s1 : Steps procs ⟨Tape.zero, 0, body0⟩
      ⟨(Tape.zero.add 0 1).add 0 1, 0,
       [.staticCall 1, .add 1, .staticCall 1, .add 1, .staticCall 1]⟩ :=
    (Steps.add_step _ 0 1 _).trans (Steps.add_step _ 0 1 _)
  let t1 := (Tape.zero.add 0 1).add 0 1
  have s2 := Steps.affine_proc_spec hp1 hmul 2 t1 0 (by simp [t1, Tape.zero])
    [.add 1, .staticCall 1, .add 1, .staticCall 1]
  let t2 := t1.set 0 ((iterAffine 2 2 : Nat) : Int)
  have s3 := Steps.add_step (procs := procs) t2 0 1 [.staticCall 1, .add 1, .staticCall 1]
  let t3 := t2.add 0 1
  have s4 := Steps.affine_proc_spec hp1 hmul 7 t3 0 (by simp [t3, t2, iterAffine])
    [.add 1, .staticCall 1]
  let t4 := t3.set 0 ((iterAffine 2 7 : Nat) : Int)
  have s5 := Steps.add_step (procs := procs) t4 0 1 [.staticCall 1]
  let t5 := t4.add 0 1
  have h255 : t5 0 = (255 : Int) := by
    have h7 : iterAffine 2 7 = 254 := by
      rw [iterAffine_two_eq]
    simp [t5, t4, h7]
  have s6 := Steps.affine_proc_spec hp1 hmul 255 t5 0 h255 []
  refine ⟨⟨t5.set 0 ((iterAffine 2 255 : Nat) : Int), 0, []⟩,
    s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))), rfl, ?_⟩
  simp only [Tape.set_self, iterAffine_two_eq]
  decide

theorem iBB_21_ge_two_pow_256_sub_2 : IBBGe 21 ((2 : Int) ^ 256 - 2) := by
  have heq : (2 : Int) ^ 256 - 2 = bb21Target := by decide
  rw [heq]
  exact exact_21.toIBBGe

theorem ki_two_pow_256_sub_2_le_21 : KiLe ((2 : Int) ^ 256 - 2) 21 := by
  have heq : (2 : Int) ^ 256 - 2 = bb21Target := by decide
  rw [heq]
  exact exact_21.toKiLe

/-! ## Selector and power-tower witnesses -/

theorem exact_16_record : ExactWitness 16 265716 := Selector.exact_16

theorem exact_17_record : ExactWitness 17 (3 ^ 52) :=
  ⟨">+<@+@@+--#<#>+++", by decide, by decide, Towers.short⟩

theorem exact_18_record : ExactWitness 18 (Towers.output 2 0 : Int) := Towers.exact_witness 2 0
theorem exact_19_record : ExactWitness 19 (Towers.output 3 0 : Int) := Towers.exact_witness 3 0
theorem exact_20_tower : ExactWitness 20 (Towers.output 4 0 : Int) := Towers.exact_witness 4 0
theorem exact_21_tower : ExactWitness 21 (Towers.output 2 1 : Int) := Towers.exact_witness 2 1
theorem exact_22_tower : ExactWitness 22 (Towers.output 3 1 : Int) := Towers.exact_witness 3 1

/-! ## Records at lengths 20 through 22 -/

theorem exact_20_record : ExactWitness 20 (Hyper.output20 : Int) := Hyper.exact_20_hyper
theorem exact_21_record : ExactWitness 21 (Hyper.output21 : Int) := Hyper.exact_21_hyper
theorem exact_22_record : ExactWitness 22 (Hyper.output22 : Int) := Hyper.exact_22_hyper

/-! ## Witnesses from `Promo.DriftRecords` -/

theorem exact_15_drift : ExactWitness 15 268435428 := by
  have h := DriftRecords.exact_witness 0
  rw [show (0 : Nat) + 2 = 2 from rfl, DriftRecords.output_two] at h
  exact h

theorem exact_16_drift : ExactWitness 16 (DriftRecords.output 3 : Int) := DriftRecords.exact_witness 1
theorem exact_17_drift : ExactWitness 17 (DriftRecords.output 4 : Int) := DriftRecords.exact_witness 2
theorem exact_18_drift : ExactWitness 18 (DriftRecords.output 5 : Int) := DriftRecords.exact_witness 3
theorem exact_19_drift : ExactWitness 19 (DriftRecords.output 6 : Int) := DriftRecords.exact_witness 4
theorem exact_20_drift : ExactWitness 20 (DriftRecords.output 7 : Int) := DriftRecords.exact_witness 5

/-! ## Witnesses from `Promo.NestedRecords` -/

theorem exact_17_nested : ExactWitness 17 (NestedRecords.output 1 : Int) := NestedRecords.exact_witness 0
theorem exact_18_nested : ExactWitness 18 (NestedRecords.output 2 : Int) := NestedRecords.exact_witness 1
theorem exact_19_nested : ExactWitness 19 (NestedRecords.output 3 : Int) := NestedRecords.exact_witness 2
theorem exact_20_nested : ExactWitness 20 (NestedRecords.outputTwice 1 : Int) := NestedRecords.exact_witness_twice 0
theorem exact_21_nested : ExactWitness 21 (NestedRecords.outputTwice 2 : Int) := NestedRecords.exact_witness_twice 1
theorem exact_22_nested : ExactWitness 22 (NestedRecords.outputTwice 3 : Int) := NestedRecords.exact_witness_twice 2

/-! ## Strict improvements over the preceding certified bounds -/

theorem record_15_gt_previous : (273 : Int) < 1092 := by decide
theorem record_16_gt_previous : (1092 : Int) < 21844 := by decide
theorem record_16_gt_intermediate : (21844 : Int) < 265716 := by decide
theorem record_17_gt_previous : (3255 : Int) < 3 ^ 52 := by decide

private theorem previous_max_lt_tower {m : Nat} (hm : 2 ≤ m) (r : Nat) :
    bb21Target < (Towers.output m r : Int) :=
  Int.lt_trans (show bb21Target < (2 ^ 256 : Nat) by decide)
    (Int.ofNat_lt.mpr (Towers.two_pow_256_lt_output hm r))

theorem record_18_gt_previous : (17684 : Int) < (Towers.output 2 0 : Int) :=
  Int.lt_trans (by decide : (17684 : Int) < bb21Target) (previous_max_lt_tower (by decide) 0)

theorem record_19_gt_previous : (81905 : Int) < (Towers.output 3 0 : Int) :=
  Int.lt_trans (by decide : (81905 : Int) < bb21Target) (previous_max_lt_tower (by decide) 0)

theorem record_20_gt_previous : (2391483 : Int) < (Towers.output 4 0 : Int) :=
  Int.lt_trans (by decide : (2391483 : Int) < bb21Target) (previous_max_lt_tower (by decide) 0)

theorem record_20_gt_tower : (Towers.output 4 0 : Int) < (Hyper.output20 : Int) :=
  Int.ofNat_lt.mpr Hyper.output_4_0_lt_output20

theorem record_21_gt_previous : bb21Target < (Hyper.output21 : Int) := by
  rw [show bb21Target = (2 : Int) ^ 256 - 2 by decide]
  exact Hyper.two_pow_256_sub_two_lt_output21

/-! ## Strict improvements over the records at `336ef89` -/

theorem record_15_gt_upstream : (1092 : Int) < 268435428 := by
  have h := DriftRecords.old_output15_lt_output_two
  rw [DriftRecords.output_two] at h
  exact Int.ofNat_lt.mpr h

theorem record_16_gt_upstream : (265716 : Int) < (DriftRecords.output 3 : Int) :=
  Int.ofNat_lt.mpr DriftRecords.old_output16_lt_output_three

private theorem upstream_lt_nested {k x : Nat} (hk : 1 ≤ k) (h : x < DriftRecords.output (k + 3)) :
    (x : Int) < (NestedRecords.output k : Int) :=
  Int.ofNat_lt.mpr (Nat.lt_trans h (NestedRecords.drift_output_lt_output hk))

theorem record_17_gt_upstream : (3 : Int) ^ 52 < (NestedRecords.output 1 : Int) := by
  have h := upstream_lt_nested (k := 1) (by decide) DriftRecords.three_pow_52_lt_output_four
  rw [Int.natCast_pow] at h
  exact h

theorem record_18_gt_upstream : (Towers.output 2 0 : Int) < (NestedRecords.output 2 : Int) :=
  upstream_lt_nested (k := 2) (by decide) DriftRecords.tower_output_2_0_lt_output_five

theorem record_19_gt_upstream : (Towers.output 3 0 : Int) < (NestedRecords.output 3 : Int) :=
  upstream_lt_nested (k := 3) (by decide) DriftRecords.tower_output_3_0_lt_output_six

theorem record_20_gt_upstream : (Hyper.output20 : Int) < (NestedRecords.outputTwice 1 : Int) :=
  Int.ofNat_lt.mpr (Nat.lt_trans DriftRecords.hyper_output20_lt_output_seven
    (NestedRecords.drift_output_lt_output_twice (k := 1) (by decide)))

theorem record_21_gt_upstream : (Hyper.output21 : Int) < (NestedRecords.outputTwice 2 : Int) :=
  Int.ofNat_lt.mpr (NestedRecords.hyper_output21_lt_output_twice (k := 2) (by decide))

theorem record_22_gt_upstream : (Hyper.output22 : Int) < (NestedRecords.outputTwice 3 : Int) :=
  Int.ofNat_lt.mpr (NestedRecords.hyper_output22_lt_output_twice (k := 3) (by decide))

private theorem selector_sub_56_eq_pow (n : Nat) (hn : 56 ≤ 2 ^ n) :
    (DriftRecords.a (2 ^ n - 56) : Int) = (2 : Int) ^ (2 ^ n - 55) - (2 : Int) ^ n + 55 := by
  let b := 2 ^ n - 56
  have hb : b + 1 = 2 ^ n - 55 := by omega
  have hpow : b + 1 < 2 ^ (b + 1) := Nat.lt_pow_self (by decide)
  have hcast : (b : Int) = (2 : Int) ^ n - 56 := by
    dsimp only [b]
    rw [Int.ofNat_sub hn, Int.natCast_pow]
    rfl
  change (DriftRecords.a b : Int) = _
  rw [DriftRecords.a_eq_pow, Int.ofNat_sub (show b ≤ 2 ^ (b + 1) - 1 by omega),
    Int.ofNat_sub (show 1 ≤ 2 ^ (b + 1) by omega), Int.natCast_pow 2 (b + 1), hb, hcast]
  have hadd (x y : Int) : x - 1 - (y - 56) = x - y + 55 := by omega
  exact hadd ((2 : Int) ^ (2 ^ n - 55)) ((2 : Int) ^ n)

theorem record_16_output_eq :
    (DriftRecords.output 3 : Int) = (2 : Int) ^ (2 ^ 60 - 55) - (2 : Int) ^ 60 + 55 :=
  (congrArg Int.ofNat DriftRecords.output_three).trans (selector_sub_56_eq_pow 60 (by decide))

/-! ## Tables of Busy Beaver lower bounds -/

/-- The original provisional lower bounds for lengths `0..21`. -/
def provisionalBusyBeaverTable : List (Nat × Int) :=
  [ (0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9),
    (10, 10), (11, 12), (12, 21), (13, 39), (14, 84), (15, 155), (16, 340),
    (17, 780), (18, 1554), (19, 9330), (20, 2391483), (21, bb21Target) ]

/-- Certified lower bounds for lengths `0..22`, with symbolic entries above length 15. -/
noncomputable def certifiedBusyBeaverTable : List (Nat × Int) :=
  [ (0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9),
    (10, 11), (11, 13), (12, 21), (13, 39), (14, 84), (15, 268435428),
    (16, DriftRecords.output 3), (17, NestedRecords.output 1), (18, NestedRecords.output 2),
    (19, NestedRecords.output 3), (20, NestedRecords.outputTwice 1),
    (21, NestedRecords.outputTwice 2), (22, NestedRecords.outputTwice 3) ]

/-- Every row `(n, z)` in `certifiedBusyBeaverTable` has a verified exact length-`n` witness. -/
theorem all_certified_exact_witnesses :
    ∀ entry ∈ certifiedBusyBeaverTable, ExactWitness entry.1 entry.2 := by
  intro entry hmem
  simp only [certifiedBusyBeaverTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exact_0
  · exact exact_1
  · exact exact_2
  · exact exact_3
  · exact exact_4
  · exact exact_5
  · exact exact_6
  · exact exact_7
  · exact exact_8
  · exact exact_9
  · exact exact_10_improved
  · exact exact_11_improved
  · exact exact_12
  · exact exact_13
  · exact exact_14
  · exact exact_15_drift
  · exact exact_16_drift
  · exact exact_17_nested
  · exact exact_18_nested
  · exact exact_19_nested
  · exact exact_20_nested
  · exact exact_21_nested
  · exact exact_22_nested

theorem all_certified_busy_beaver_lower_bounds :
    ∀ entry ∈ certifiedBusyBeaverTable, IBBGe entry.1 entry.2 :=
  fun entry hmem => (all_certified_exact_witnesses entry hmem).toIBBGe

/-- Every row of the original provisional table satisfies `iBB(n) ≥ z`. -/
theorem all_provisional_busy_beaver_lower_bounds :
    ∀ entry ∈ provisionalBusyBeaverTable, IBBGe entry.1 entry.2 := by
  intro entry hmem
  simp only [provisionalBusyBeaverTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exact_0.toIBBGe
  · exact exact_1.toIBBGe
  · exact exact_2.toIBBGe
  · exact exact_3.toIBBGe
  · exact exact_4.toIBBGe
  · exact exact_5.toIBBGe
  · exact exact_6.toIBBGe
  · exact exact_7.toIBBGe
  · exact exact_8.toIBBGe
  · exact exact_9.toIBBGe
  · exact exact_10_improved.toIBBGe_of_le (by omega)
  · exact exact_11_improved.toIBBGe_of_le (by omega)
  · exact exact_12.toIBBGe
  · exact exact_13.toIBBGe
  · exact exact_14.toIBBGe
  · exact exact_15_improved.toIBBGe_of_le (by omega)
  · exact exact_16_improved.toIBBGe_of_le (by omega)
  · exact exact_17_improved.toIBBGe_of_le (by omega)
  · exact exact_18_improved.toIBBGe_of_le (by omega)
  · exact exact_19_improved.toIBBGe_of_le (by omega)
  · exact exact_20.toIBBGe
  · exact exact_21.toIBBGe

end Promo.Bounds
