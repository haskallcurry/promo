import Promo.RegisterMachine

namespace Promo.Partrec

open Promo Promo.RM

/-!
# Kleene Partial Recursive Functions and Turing Completeness of Promo v1

This module proves full Turing completeness of Promo v1 with zero external
dependencies and zero custom axioms:

1. **Kleene Partial Recursive Functions** (`PartrecCode k` and `PartrecEval`):
   the standard inductive closure of zero, successor, projections, composition,
   primitive recursion, and unbounded minimization (`rfind`).
2. **Composable Register-Machine Block Algebra** (`RMBlock`, `seq`, `ifNZ`, `whileNZ`,
   and register macros `blkClear`, `blkMoveAdd`, `blkCopy`).
3. **Verified Compiler** (`compileCode`, `compileUnary`): compiles every `PartrecCode k`
   to a well-formed Shepherdson-Sturgis register machine, preserving both exact halting
   outputs and divergence.
4. **Main Turing Completeness Theorems**:
   - `promo_turing_complete_nat`: every unary partial recursive function `ℕ →. ℕ`
     is computed by an explicit six-symbol xPromo word (`compileToPromoNat c`).
   - `promo_turing_complete_int`: every unary partial computable function `ℤ →. ℤ`
     (encoded via the canonical `ℤ ≃ ℕ` bijection `encodeInt`/`decodeInt`) is computed
     by an explicit six-symbol xPromo word (`compileToPromoInt c`).
-/

/-! ## 1. Kleene Partial Recursive Functions -/

/-- Codes for `k`-ary Kleene partial recursive functions `ℕᵏ →. ℕ`. -/
inductive PartrecCode : Nat → Type where
  | zero : PartrecCode 0
  | succ : PartrecCode 1
  | proj {k : Nat} (i : Fin k) : PartrecCode k
  | comp {k m : Nat} (f : PartrecCode m) (gs : Fin m → PartrecCode k) : PartrecCode k
  | prec {k : Nat} (f : PartrecCode k) (g : PartrecCode (k + 2)) : PartrecCode (k + 1)
  | rfind {k : Nat} (f : PartrecCode (k + 1)) : PartrecCode k

/-- Prepend a value to a `Fin k → Nat` argument tuple. -/
def finCons {k : Nat} (a : Nat) (f : Fin k → Nat) : Fin (k + 1) → Nat :=
  fun i => Fin.cases a f i

/-- Drop the head of a `Fin (k + 1) → Nat` argument tuple. -/
def finTail {k : Nat} (f : Fin (k + 1) → Nat) : Fin k → Nat :=
  fun i => f i.succ

@[simp] theorem finCons_zero {k : Nat} (a : Nat) (f : Fin k → Nat) :
    finCons a f 0 = a := rfl

@[simp] theorem finCons_succ {k : Nat} (a : Nat) (f : Fin k → Nat) (i : Fin k) :
    finCons a f i.succ = f i := rfl

theorem finCons_eta {k : Nat} (f : Fin (k + 1) → Nat) :
    finCons (f 0) (finTail f) = f := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- Exact relational semantics `PartrecEval c args y`: `c` halts on `args` with value `y`. -/
inductive PartrecEval : {k : Nat} → PartrecCode k → (Fin k → Nat) → Nat → Prop where
  | zero (args : Fin 0 → Nat) :
      PartrecEval .zero args 0
  | succ (args : Fin 1 → Nat) :
      PartrecEval .succ args (args 0 + 1)
  | proj {k : Nat} (i : Fin k) (args : Fin k → Nat) :
      PartrecEval (.proj i) args (args i)
  | comp {k m : Nat} {f : PartrecCode m} {gs : Fin m → PartrecCode k}
      {args : Fin k → Nat} {ys : Fin m → Nat} {out : Nat} :
      (∀ j : Fin m, PartrecEval (gs j) args (ys j)) →
      PartrecEval f ys out →
      PartrecEval (.comp f gs) args out
  | prec_zero {k : Nat} {f : PartrecCode k} {g : PartrecCode (k + 2)}
      {args : Fin (k + 1) → Nat} {out : Nat} :
      args 0 = 0 →
      PartrecEval f (finTail args) out →
      PartrecEval (.prec f g) args out
  | prec_succ {k : Nat} {f : PartrecCode k} {g : PartrecCode (k + 2)}
      {args : Fin (k + 1) → Nat} {n r out : Nat} :
      args 0 = n + 1 →
      PartrecEval (.prec f g) (finCons n (finTail args)) r →
      PartrecEval g (finCons n (finCons r (finTail args))) out →
      PartrecEval (.prec f g) args out
  | rfind {k : Nat} {f : PartrecCode (k + 1)} {args : Fin k → Nat} {n : Nat} (vs : Nat → Nat) :
      PartrecEval f (finCons n args) 0 →
      (∀ m : Nat, m < n → PartrecEval f (finCons m args) (vs m + 1)) →
      PartrecEval (.rfind f) args n

theorem PartrecEval.deterministic :
    ∀ {k : Nat} {c : PartrecCode k} {args : Fin k → Nat} {y1 y2 : Nat},
      PartrecEval c args y1 → PartrecEval c args y2 → y1 = y2 := by
  intro k c args y1 y2 h1
  induction h1 generalizing y2 with
  | zero _ =>
    intro h2; cases h2; rfl
  | succ _ =>
    intro h2; cases h2; rfl
  | proj _ _ =>
    intro h2; cases h2; rfl
  | comp hgs hf ih_gs ih_f =>
    intro h2
    cases h2 with
    | comp hgs2 hf2 =>
      have hys : _ = _ := funext (fun j => ih_gs j (hgs2 j))
      rw [hys] at ih_f
      exact ih_f hf2
  | prec_zero h0 hf ih_f =>
    intro h2
    cases h2 with
    | prec_zero _ hf2 => exact ih_f hf2
    | prec_succ hsucc _ _ => omega
  | prec_succ hsucc hp hg ih_p ih_g =>
    intro h2
    cases h2 with
    | prec_zero h0 _ => omega
    | prec_succ hsucc2 hp2 hg2 =>
      have hn : _ = _ := Nat.succ.inj (hsucc.symm.trans hsucc2)
      subst hn
      have hr := ih_p hp2
      subst hr
      exact ih_g hg2
  | @rfind _ _ _ n1 vs1 hf0 hpos ih_0 ih_pos =>
    intro h2
    cases h2 with
    | rfind vs2 hf02 hpos2 =>
      by_cases hlt : n1 < y2
      · have := ih_0 (hpos2 n1 hlt)
        omega
      · by_cases hgt : y2 < n1
        · have := ih_pos y2 hgt hf02
          omega
        · omega

/-! ## 2. Composable Register-Machine Block Algebra -/

/-- A single-entry, single-exit register machine block:
    instructions are indexed `0 .. instrs.length - 1`, and `none` denotes block exit. -/
abbrev RMBlock := List RMInstr

namespace RMBlock

def entry (B : RMBlock) : Option Nat :=
  if B.isEmpty then none else some 0

def toProg (B : RMBlock) : RMProg :=
  { instrs := B, entry := B.entry }

def wf (B : RMBlock) : Prop :=
  ∀ (i : Nat) (ins : RMInstr), B[i]? = some ins → RMInstr.wf B.length ins

theorem toProg_wf {B : RMBlock} (hwf : B.wf) : B.toProg.wf := by
  refine ⟨?_, hwf⟩
  intro j hj
  unfold toProg entry at hj
  cases B with
  | nil => simp at hj
  | cons _ _ =>
    simp at hj
    subst hj
    exact Nat.succ_pos _

/-- Map all jump targets in an instruction using `f`. -/
def mapTarget (f : Option Nat → Option Nat) : RMInstr → RMInstr
  | .inc r next => .inc r (f next)
  | .dec r next => .dec r (f next)
  | .jump next => .jump (f next)
  | .jnz r yes no => .jnz r (f yes) (f no)

/-- General block execution starting from `B.entry` on registers `regs`. -/
def Halts (B : RMBlock) (regs regs' : Regs) : Prop :=
  RMSteps B.toProg ⟨B.entry, regs⟩ ⟨none, regs'⟩

def Diverges (B : RMBlock) (regs : Regs) : Prop :=
  ∀ n : Nat, ∃ c : RMConfig, RMStepN B.toProg n ⟨B.entry, regs⟩ c

/-- Any execution of `B` that starts at `pc` inside `B` can be embedded into a larger
    program `Q` whenever `B` appears relocated at offset `off` with exit target `exitPc`. -/
theorem embed_stepN {B : RMBlock} {Q : RMProg} {off : Nat} {exitPc : Option Nat}
    (f : Option Nat → Option Nat)
    (_hf_none : f none = exitPc)
    (hf_some : ∀ i, i < B.length → f (some i) = some (off + i))
    (hembed : ∀ i ins, B[i]? = some ins → Q.instrs[off + i]? = some (mapTarget f ins))
    {n : Nat} {pc1 pc2 : Option Nat} {r1 r2 : Regs}
    (hrun : RMStepN B.toProg n ⟨pc1, r1⟩ ⟨pc2, r2⟩) :
    RMStepN Q n ⟨f pc1, r1⟩ ⟨f pc2, r2⟩ := by
  generalize hc1 : (⟨pc1, r1⟩ : RMConfig) = c1 at hrun
  generalize hc2 : (⟨pc2, r2⟩ : RMConfig) = c2 at hrun
  induction hrun generalizing pc1 pc2 r1 r2 with
  | refl c =>
    subst hc1
    injection hc2 with e1 e2
    subst e1; subst e2
    exact .refl _
  | @tail k ca cb cc hs _ ih =>
    subst hc1
    cases cb with
    | mk pcb rb =>
      have hstep : rmStep Q ⟨f pc1, r1⟩ = some ⟨f pcb, rb⟩ := by
        cases pc1 with
        | none => simp [rmStep] at hs
        | some i =>
          cases hget : B[i]? with
          | none => simp [rmStep, toProg, hget] at hs
          | some ins =>
            have hi : i < B.length := by
              by_cases h : i < B.length
              · exact h
              · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
            have hq := hembed i ins hget
            simp only [rmStep, toProg, hget] at hs
            cases ins with
            | inc r next =>
              simp only [Option.some.injEq, RMConfig.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              simp [rmStep, hf_some i hi, hq, mapTarget]
            | dec r next =>
              simp only [Option.some.injEq, RMConfig.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              simp [rmStep, hf_some i hi, hq, mapTarget]
            | jump next =>
              simp only [Option.some.injEq, RMConfig.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              simp [rmStep, hf_some i hi, hq, mapTarget]
            | jnz r yes no =>
              simp only [Option.some.injEq, RMConfig.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              by_cases hnz : r1 r ≠ 0
              · simp [rmStep, hf_some i hi, hq, mapTarget, hnz]
              · simp [rmStep, hf_some i hi, hq, mapTarget, hnz]
      exact .tail hstep (ih rfl hc2)

theorem stepN_prefix {Q : RMProg} {a b : Nat} {c1 c2 : RMConfig}
    (h : RMStepN Q a c1 c2) (hle : b ≤ a) : ∃ c, RMStepN Q b c1 c := by
  induction b generalizing a c1 with
  | zero => exact ⟨c1, .refl c1⟩
  | succ k ih =>
    cases h with
    | refl _ => omega
    | tail hs hrest =>
      rcases ih hrest (by omega) with ⟨c, hc⟩
      exact ⟨c, .tail hs hc⟩

/-! ### Sequential composition `seq A B` -/

def seq (A B : RMBlock) : RMBlock :=
  let exitA : Option Nat := if B.isEmpty then none else some A.length
  let fA : Option Nat → Option Nat := fun o => match o with | none => exitA | some i => some i
  let fB : Option Nat → Option Nat := fun o => match o with | none => none | some i => some (A.length + i)
  A.map (mapTarget fA) ++ B.map (mapTarget fB)

private theorem mapTarget_wf {m n : Nat} {f : Option Nat → Option Nat} {ins : RMInstr}
    (ho : RMInstr.wf m ins)
    (hf : ∀ o j, (∀ k, o = some k → k < m) → f o = some j → j < n) :
    RMInstr.wf n (mapTarget f ins) := by
  cases ins with
  | inc r next => exact ⟨ho.1, fun j hj => hf next j ho.2 hj⟩
  | dec r next => exact ⟨ho.1, fun j hj => hf next j ho.2 hj⟩
  | jump next => exact fun j hj => hf next j ho hj
  | jnz r y z => exact ⟨ho.1, fun j hj => hf y j ho.2.1 hj, fun j hj => hf z j ho.2.2 hj⟩

theorem seq_wf {A B : RMBlock} (hA : A.wf) (hB : B.wf) : (seq A B).wf := by
  intro i ins hget
  unfold seq at hget
  have hlen : (seq A B).length = A.length + B.length := by simp [seq]
  rw [hlen]
  by_cases hi : i < A.length
  · rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map] at hget
    cases hAi : A[i]? with
    | none => rw [hAi] at hget; cases hget
    | some orig =>
      rw [hAi] at hget
      injection hget with eq; subst eq
      apply mapTarget_wf (hA i orig hAi)
      intro o j hok hj
      cases o with
      | none =>
        cases B with
        | nil => simp at hj
        | cons _ _ => simp at hj ⊢; omega
      | some k =>
        simp at hj; subst hj
        have := hok k rfl; omega
  · rw [List.getElem?_append_right (by simp; omega)] at hget
    simp only [List.length_map, List.getElem?_map] at hget
    cases hBi : B[i - A.length]? with
    | none => rw [hBi] at hget; cases hget
    | some orig =>
      rw [hBi] at hget
      injection hget with eq; subst eq
      apply mapTarget_wf (hB (i - A.length) orig hBi)
      intro o j hok hj
      cases o with
      | none => simp at hj
      | some k =>
        simp at hj; subst hj
        have := hok k rfl; omega

private theorem seq_embed_A {A B : RMBlock} {n : Nat} {regs1 regs2 : Regs} {pc2 : Option Nat}
    (hrun : RMStepN A.toProg n ⟨A.entry, regs1⟩ ⟨pc2, regs2⟩) :
    let exitA : Option Nat := if B.isEmpty then none else some A.length
    let fA : Option Nat → Option Nat := fun o => match o with | none => exitA | some i => some i
    RMStepN (seq A B).toProg n ⟨(seq A B).entry, regs1⟩ ⟨fA pc2, regs2⟩ := by
  intro exitA fA
  have hentry : fA A.entry = (seq A B).entry := by
    cases A <;> cases B <;> rfl
  rw [← hentry]
  apply embed_stepN (off := 0) (exitPc := exitA) fA rfl (fun i _ => by simp [fA])
  · intro i ins hAi
    have hi : i < A.length := by
      by_cases h : i < A.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hAi; cases hAi
    simp only [Nat.zero_add, toProg, seq]
    rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, hAi]
    rfl
  · exact hrun

private theorem seq_embed_B {A B : RMBlock} {n : Nat} {regs1 regs2 : Regs} {pc2 : Option Nat}
    (hrun : RMStepN B.toProg n ⟨B.entry, regs1⟩ ⟨pc2, regs2⟩) :
    let exitA : Option Nat := if B.isEmpty then none else some A.length
    let fB : Option Nat → Option Nat := fun o => match o with | none => none | some i => some (A.length + i)
    RMStepN (seq A B).toProg n ⟨exitA, regs1⟩ ⟨fB pc2, regs2⟩ := by
  intro exitA fB
  have hentry : fB B.entry = exitA := by
    cases B <;> simp [entry, fB, exitA]
  rw [← hentry]
  apply embed_stepN (off := A.length) (exitPc := none) fB rfl (fun i _ => rfl)
  · intro i ins hBi
    simp only [toProg, seq]
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_map, hBi]
    rfl
  · exact hrun

theorem seq_halts {A B : RMBlock} {r0 r1 r2 : Regs}
    (hA : A.Halts r0 r1) (hB : B.Halts r1 r2) : (seq A B).Halts r0 r2 := by
  rcases hA with ⟨nA, hnA⟩
  rcases hB with ⟨nB, hnB⟩
  exact ⟨nA + nB, (seq_embed_A hnA).trans (seq_embed_B hnB)⟩

theorem seq_diverges_left {A B : RMBlock} {r0 : Regs}
    (hA : A.Diverges r0) : (seq A B).Diverges r0 := by
  intro N
  rcases hA N with ⟨⟨pc, regs⟩, hrun⟩
  exact ⟨_, seq_embed_A hrun⟩

theorem seq_diverges_right {A B : RMBlock} {r0 r1 : Regs}
    (hA : A.Halts r0 r1) (hB : B.Diverges r1) : (seq A B).Diverges r0 := by
  rcases hA with ⟨nA, hnA⟩
  intro N
  rcases hB N with ⟨⟨pc, regs⟩, hrun⟩
  exact stepN_prefix ((seq_embed_A hnA).trans (seq_embed_B hrun)) (by omega)

/-! ### Conditional branch `ifNZ r thenB elseB` -/

def ifNZ (r : Nat) (thenB elseB : RMBlock) : RMBlock :=
  let thenEntry : Option Nat := if thenB.isEmpty then none else some 1
  let elseEntry : Option Nat := if elseB.isEmpty then none else some (1 + thenB.length)
  let fT : Option Nat → Option Nat := fun o => match o with | none => none | some i => some (1 + i)
  let fE : Option Nat → Option Nat := fun o => match o with | none => none | some i => some (1 + thenB.length + i)
  .jnz r thenEntry elseEntry :: (thenB.map (mapTarget fT) ++ elseB.map (mapTarget fE))

theorem ifNZ_wf {r : Nat} (hr : 1 ≤ r) {thenB elseB : RMBlock}
    (hT : thenB.wf) (hE : elseB.wf) : (ifNZ r thenB elseB).wf := by
  intro i ins hget
  have hlen : (ifNZ r thenB elseB).length = 1 + thenB.length + elseB.length := by
    simp [ifNZ]; omega
  rw [hlen]
  cases i with
  | zero =>
    simp [ifNZ] at hget; subst hget
    refine ⟨hr, ?_, ?_⟩
    · intro j hj
      cases thenB with
      | nil => simp at hj
      | cons _ _ => simp at hj ⊢; omega
    · intro j hj
      cases elseB with
      | nil => simp at hj
      | cons _ _ => simp at hj ⊢; omega
  | succ k =>
    simp only [ifNZ, List.getElem?_cons_succ] at hget
    by_cases hk : k < thenB.length
    · rw [List.getElem?_append_left (by simp [hk]), List.getElem?_map] at hget
      cases hTi : thenB[k]? with
      | none => rw [hTi] at hget; cases hget
      | some orig =>
        rw [hTi] at hget; injection hget with eq; subst eq
        apply mapTarget_wf (hT k orig hTi)
        intro o j hom hj
        cases o with
        | none => simp at hj
        | some m => simp at hj; have := hom m rfl; omega
    · rw [List.getElem?_append_right (by simp; omega)] at hget
      simp only [List.length_map, List.getElem?_map] at hget
      cases hEi : elseB[k - thenB.length]? with
      | none => rw [hEi] at hget; cases hget
      | some orig =>
        rw [hEi] at hget; injection hget with eq; subst eq
        apply mapTarget_wf (hE (k - thenB.length) orig hEi)
        intro o j hom hj
        cases o with
        | none => simp at hj
        | some m => simp at hj; have := hom m rfl; omega

private theorem ifNZ_embed_then {r : Nat} {thenB elseB : RMBlock}
    {n : Nat} {regs1 regs2 : Regs} {pc2 : Option Nat}
    (hnz : regs1 r ≠ 0)
    (hrun : RMStepN thenB.toProg n ⟨thenB.entry, regs1⟩ ⟨pc2, regs2⟩) :
    let fT : Option Nat → Option Nat := fun o => match o with | none => none | some i => some (1 + i)
    RMStepN (ifNZ r thenB elseB).toProg (n + 1) ⟨(ifNZ r thenB elseB).entry, regs1⟩ ⟨fT pc2, regs2⟩ := by
  intro fT
  have s0 : rmStep (ifNZ r thenB elseB).toProg ⟨(ifNZ r thenB elseB).entry, regs1⟩ =
      some ⟨fT thenB.entry, regs1⟩ := by
    have hent : fT thenB.entry = (if thenB.isEmpty then none else some 1) := by
      cases thenB <;> simp [entry, fT]
    rw [hent]
    simp [rmStep, toProg, entry, ifNZ, hnz]
  have hem : RMStepN (ifNZ r thenB elseB).toProg n ⟨fT thenB.entry, regs1⟩ ⟨fT pc2, regs2⟩ := by
    apply embed_stepN (off := 1) (exitPc := none) fT rfl (fun i _ => rfl)
    · intro i ins hTi
      have hi : i < thenB.length := by
        by_cases h : i < thenB.length
        · exact h
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hTi; cases hTi
      simp only [toProg, ifNZ]
      have hidx : 1 + i = i + 1 := by omega
      rw [hidx, List.getElem?_cons_succ, List.getElem?_append_left (by simp [hi]),
        List.getElem?_map, hTi]
      rfl
    · exact hrun
  exact .tail s0 hem

private theorem ifNZ_embed_else {r : Nat} {thenB elseB : RMBlock}
    {n : Nat} {regs1 regs2 : Regs} {pc2 : Option Nat}
    (hz : regs1 r = 0)
    (hrun : RMStepN elseB.toProg n ⟨elseB.entry, regs1⟩ ⟨pc2, regs2⟩) :
    let fE : Option Nat → Option Nat := fun o => match o with | none => none | some i => some (1 + thenB.length + i)
    RMStepN (ifNZ r thenB elseB).toProg (n + 1) ⟨(ifNZ r thenB elseB).entry, regs1⟩ ⟨fE pc2, regs2⟩ := by
  intro fE
  have s0 : rmStep (ifNZ r thenB elseB).toProg ⟨(ifNZ r thenB elseB).entry, regs1⟩ =
      some ⟨fE elseB.entry, regs1⟩ := by
    have hent : fE elseB.entry = (if elseB.isEmpty then none else some (1 + thenB.length)) := by
      cases elseB <;> simp [entry, fE]
    rw [hent]
    simp [rmStep, toProg, entry, ifNZ, hz]
  have hem : RMStepN (ifNZ r thenB elseB).toProg n ⟨fE elseB.entry, regs1⟩ ⟨fE pc2, regs2⟩ := by
    apply embed_stepN (off := 1 + thenB.length) (exitPc := none) fE rfl (fun i _ => rfl)
    · intro i ins hEi
      simp only [toProg, ifNZ]
      have hidx : 1 + thenB.length + i = (thenB.length + i) + 1 := by omega
      rw [hidx, List.getElem?_cons_succ, List.getElem?_append_right (by simp),
        List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, hEi]
      rfl
    · exact hrun
  exact .tail s0 hem

theorem ifNZ_halts_nz {r : Nat} {thenB elseB : RMBlock} {r0 r1 : Regs}
    (hnz : r0 r ≠ 0) (hT : thenB.Halts r0 r1) : (ifNZ r thenB elseB).Halts r0 r1 := by
  rcases hT with ⟨n, hn⟩
  exact ⟨n + 1, ifNZ_embed_then hnz hn⟩

theorem ifNZ_halts_z {r : Nat} {thenB elseB : RMBlock} {r0 r1 : Regs}
    (hz : r0 r = 0) (hE : elseB.Halts r0 r1) : (ifNZ r thenB elseB).Halts r0 r1 := by
  rcases hE with ⟨n, hn⟩
  exact ⟨n + 1, ifNZ_embed_else hz hn⟩

theorem ifNZ_diverges_nz {r : Nat} {thenB elseB : RMBlock} {r0 : Regs}
    (hnz : r0 r ≠ 0) (hT : thenB.Diverges r0) : (ifNZ r thenB elseB).Diverges r0 := by
  intro N
  rcases hT N with ⟨⟨pc, regs⟩, hn⟩
  exact stepN_prefix (ifNZ_embed_then hnz hn) (by omega)

theorem ifNZ_diverges_z {r : Nat} {thenB elseB : RMBlock} {r0 : Regs}
    (hz : r0 r = 0) (hE : elseB.Diverges r0) : (ifNZ r thenB elseB).Diverges r0 := by
  intro N
  rcases hE N with ⟨⟨pc, regs⟩, hn⟩
  exact stepN_prefix (ifNZ_embed_else hz hn) (by omega)

/-! ### While-nonzero loop `whileNZ r body` -/

def whileNZ (r : Nat) (body : RMBlock) : RMBlock :=
  let bodyEntry : Option Nat := if body.isEmpty then some 0 else some 1
  let fB : Option Nat → Option Nat := fun o => match o with | none => some 0 | some i => some (1 + i)
  .jnz r bodyEntry none :: body.map (mapTarget fB)

theorem whileNZ_wf {r : Nat} (hr : 1 ≤ r) {body : RMBlock} (hB : body.wf) :
    (whileNZ r body).wf := by
  intro i ins hget
  have hlen : (whileNZ r body).length = 1 + body.length := by simp [whileNZ]; omega
  rw [hlen]
  cases i with
  | zero =>
    simp [whileNZ] at hget; subst hget
    refine ⟨hr, ?_, fun j hj => by cases hj⟩
    intro j hj
    cases body with
    | nil => simp at hj; omega
    | cons _ _ => simp at hj ⊢; omega
  | succ k =>
    simp only [whileNZ, List.getElem?_cons_succ, List.getElem?_map] at hget
    cases hBk : body[k]? with
    | none => rw [hBk] at hget; cases hget
    | some orig =>
      rw [hBk] at hget; injection hget with eq; subst eq
      apply mapTarget_wf (hB k orig hBk)
      intro o j hom hj
      cases o with
      | none => simp at hj; omega
      | some m => simp at hj; have := hom m rfl; omega

theorem whileNZ_exit {r : Nat} {body : RMBlock} {regs : Regs} (hz : regs r = 0) :
    (whileNZ r body).Halts regs regs := by
  refine ⟨1, .single ?_⟩
  simp [rmStep, toProg, entry, whileNZ, hz]

theorem whileNZ_iter_stepN {r : Nat} {body : RMBlock} {regs1 regs2 : Regs} {n : Nat} {pc2 : Option Nat}
    (hnz : regs1 r ≠ 0)
    (hrun : RMStepN body.toProg n ⟨body.entry, regs1⟩ ⟨pc2, regs2⟩) :
    let fB : Option Nat → Option Nat := fun o => match o with | none => some 0 | some i => some (1 + i)
    RMStepN (whileNZ r body).toProg (n + 1) ⟨(whileNZ r body).entry, regs1⟩ ⟨fB pc2, regs2⟩ := by
  intro fB
  have s0 : rmStep (whileNZ r body).toProg ⟨(whileNZ r body).entry, regs1⟩ =
      some ⟨fB body.entry, regs1⟩ := by
    have hent : fB body.entry = (if body.isEmpty then some 0 else some 1) := by
      cases body <;> simp [entry, fB]
    rw [hent]
    simp [rmStep, toProg, entry, whileNZ, hnz]
  have hem : RMStepN (whileNZ r body).toProg n ⟨fB body.entry, regs1⟩ ⟨fB pc2, regs2⟩ := by
    apply embed_stepN (off := 1) (exitPc := some 0) fB rfl (fun i _ => rfl)
    · intro i ins hBi
      simp only [toProg, whileNZ]
      have hidx : 1 + i = i + 1 := by omega
      rw [hidx, List.getElem?_cons_succ, List.getElem?_map, hBi]
      rfl
    · exact hrun
  exact .tail s0 hem

theorem whileNZ_iter {r : Nat} {body : RMBlock} {regs1 regs2 : Regs}
    (hnz : regs1 r ≠ 0) (hB : body.Halts regs1 regs2) :
    ∃ n, 1 ≤ n ∧ RMStepN (whileNZ r body).toProg n
      ⟨(whileNZ r body).entry, regs1⟩ ⟨(whileNZ r body).entry, regs2⟩ := by
  rcases hB with ⟨n, hn⟩
  exact ⟨n + 1, Nat.succ_pos n, whileNZ_iter_stepN hnz hn⟩

theorem whileNZ_step_halts {r : Nat} {body : RMBlock} {r0 r1 r2 : Regs}
    (hnz : r0 r ≠ 0) (hB : body.Halts r0 r1) (hrest : (whileNZ r body).Halts r1 r2) :
    (whileNZ r body).Halts r0 r2 := by
  rcases whileNZ_iter hnz hB with ⟨n1, _, hn1⟩
  rcases hrest with ⟨n2, hn2⟩
  exact ⟨n1 + n2, hn1.trans hn2⟩

theorem whileNZ_diverges_body {r : Nat} {body : RMBlock} {r0 : Regs}
    (hnz : r0 r ≠ 0) (hB : body.Diverges r0) : (whileNZ r body).Diverges r0 := by
  intro N
  rcases hB N with ⟨⟨pc, regs⟩, hn⟩
  exact stepN_prefix (whileNZ_iter_stepN hnz hn) (by omega)

theorem whileNZ_step_diverges {r : Nat} {body : RMBlock} {r0 r1 : Regs}
    (hnz : r0 r ≠ 0) (hB : body.Halts r0 r1) (hrest : (whileNZ r body).Diverges r1) :
    (whileNZ r body).Diverges r0 := by
  rcases whileNZ_iter hnz hB with ⟨n1, _, hn1⟩
  intro N
  rcases hrest N with ⟨c, hn2⟩
  exact stepN_prefix (hn1.trans hn2) (by omega)

/-- Infinite-loop divergence principle: if an invariant `Inv` guarantees `r ≠ 0` and
    `body` halts preserving `Inv`, then `whileNZ r body` diverges from any `Inv` state. -/
theorem whileNZ_diverges_inv {r : Nat} {body : RMBlock} (Inv : Regs → Prop)
    (hstep : ∀ regs, Inv regs → regs r ≠ 0 ∧ ∃ regs', body.Halts regs regs' ∧ Inv regs')
    {r0 : Regs} (h0 : Inv r0) : (whileNZ r body).Diverges r0 := by
  have hiter : ∀ k : Nat, ∀ regs, Inv regs →
      ∃ n regs', k ≤ n ∧ Inv regs' ∧
        RMStepN (whileNZ r body).toProg n
          ⟨(whileNZ r body).entry, regs⟩ ⟨(whileNZ r body).entry, regs'⟩ := by
    intro k
    induction k with
    | zero => intro regs hI; exact ⟨0, regs, Nat.le_refl 0, hI, .refl _⟩
    | succ m ih =>
      intro regs hI
      rcases hstep regs hI with ⟨hnz, regs1, hB, hI1⟩
      rcases whileNZ_iter hnz hB with ⟨n1, hn1ge, hn1⟩
      rcases ih regs1 hI1 with ⟨n2, regs2, hn2ge, hI2, hn2⟩
      exact ⟨n1 + n2, regs2, by omega, hI2, hn1.trans hn2⟩
  intro N
  rcases hiter N r0 h0 with ⟨n, _, hge, _, hrun⟩
  exact stepN_prefix hrun hge

/-! ### Primitive register macros -/

def blkSkip : RMBlock := []
def blkInc (r : Nat) : RMBlock := [.inc r none]
def blkDec (r : Nat) : RMBlock := [.dec r none]
def blkClear (r : Nat) : RMBlock := whileNZ r (blkDec r)
def blkMoveAdd (src dst : Nat) : RMBlock := whileNZ src (seq (blkDec src) (blkInc dst))
def blkCopy (src dst tmp : Nat) : RMBlock :=
  seq (blkClear dst)
    (seq (whileNZ src (seq (blkDec src) (seq (blkInc dst) (blkInc tmp))))
      (blkMoveAdd tmp src))

theorem blkSkip_wf : blkSkip.wf := by intro i ins h; cases h
theorem blkInc_wf {r : Nat} (hr : 1 ≤ r) : (blkInc r).wf := by
  intro i ins h; cases i with
  | zero => simp [blkInc] at h; subst h; exact ⟨hr, fun j hj => by cases hj⟩
  | succ _ => simp [blkInc] at h
theorem blkDec_wf {r : Nat} (hr : 1 ≤ r) : (blkDec r).wf := by
  intro i ins h; cases i with
  | zero => simp [blkDec] at h; subst h; exact ⟨hr, fun j hj => by cases hj⟩
  | succ _ => simp [blkDec] at h
theorem blkClear_wf {r : Nat} (hr : 1 ≤ r) : (blkClear r).wf :=
  whileNZ_wf hr (blkDec_wf hr)
theorem blkMoveAdd_wf {src dst : Nat} (hs : 1 ≤ src) (hd : 1 ≤ dst) : (blkMoveAdd src dst).wf :=
  whileNZ_wf hs (seq_wf (blkDec_wf hs) (blkInc_wf hd))
theorem blkCopy_wf {src dst tmp : Nat} (hs : 1 ≤ src) (hd : 1 ≤ dst) (ht : 1 ≤ tmp) :
    (blkCopy src dst tmp).wf :=
  seq_wf (blkClear_wf hd)
    (seq_wf (whileNZ_wf hs (seq_wf (blkDec_wf hs) (seq_wf (blkInc_wf hd) (blkInc_wf ht))))
      (blkMoveAdd_wf ht hs))

theorem blkSkip_halts (regs : Regs) : blkSkip.Halts regs regs :=
  ⟨0, .refl _⟩

theorem blkInc_halts (r : Nat) (regs : Regs) :
    (blkInc r).Halts regs (regs.set r (regs r + 1)) := by
  refine ⟨1, .single ?_⟩
  simp [rmStep, toProg, entry, blkInc]

theorem blkDec_halts (r : Nat) (regs : Regs) :
    (blkDec r).Halts regs (regs.set r (regs r - 1)) := by
  refine ⟨1, .single ?_⟩
  simp [rmStep, toProg, entry, blkDec]

theorem blkClear_halts (r : Nat) (k : Nat) (regs : Regs) (hr : regs r = (k : Int)) :
    (blkClear r).Halts regs (regs.set r 0) := by
  induction k generalizing regs with
  | zero =>
    have heq : regs.set r 0 = regs := by
      funext a; by_cases h : a = r <;> simp [Regs.set, h, hr]
    rw [heq]
    exact whileNZ_exit hr
  | succ j ih =>
    have hnz : regs r ≠ 0 := by omega
    have hstep := blkDec_halts r regs
    have hrec := ih (regs.set r (regs r - 1)) (by simp [hr])
    rw [Regs.set_set_self] at hrec
    exact whileNZ_step_halts hnz hstep hrec

theorem blkMoveAdd_halts {src dst : Nat} (hne : src ≠ dst) (k : Nat) (regs : Regs)
    (hsrc : regs src = (k : Int)) :
    (blkMoveAdd src dst).Halts regs ((regs.set src 0).set dst (regs dst + k)) := by
  induction k generalizing regs with
  | zero =>
    have heq : (regs.set src 0).set dst (regs dst + (0 : Nat)) = regs := by
      funext a
      by_cases hd : a = dst
      · subst hd; simp [Regs.set]
      · by_cases hs : a = src
        · subst hs; simp [Regs.set, hd, hsrc]
        · simp [Regs.set, hd, hs]
    rw [heq]
    exact whileNZ_exit hsrc
  | succ j ih =>
    have hnz : regs src ≠ 0 := by omega
    have hbody := seq_halts (blkDec_halts src regs) (blkInc_halts dst _)
    let r1 := (regs.set src (regs src - 1)).set dst ((regs.set src (regs src - 1)) dst + 1)
    have hr1s : r1 src = (j : Int) := by simp [r1, Regs.set, hne, hsrc]
    have hrec := ih r1 hr1s
    have hfin : (r1.set src 0).set dst (r1 dst + (j : Int)) =
        (regs.set src 0).set dst (regs dst + ((j + 1 : Nat) : Int)) := by
      funext a
      by_cases hd : a = dst
      · subst hd; simp [r1, Regs.set, hne.symm]; omega
      · by_cases hs : a = src
        · subst hs; simp [r1, Regs.set, hd]
        · simp [r1, Regs.set, hd, hs]
    rw [hfin] at hrec
    exact whileNZ_step_halts hnz hbody hrec

theorem blkCopy_halts {src dst tmp : Nat} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (v d : Nat) (regs : Regs) (hs : regs src = (v : Int)) (hd : regs dst = (d : Int))
    (ht : regs tmp = 0) :
    (blkCopy src dst tmp).Halts regs (regs.set dst (v : Int)) := by
  unfold blkCopy
  have s1 := blkClear_halts dst d regs hd
  let r1 := regs.set dst 0
  -- Loop: transfer `v` from `src` into both `dst` and `tmp`
  have hloop : ∀ (k : Nat) (r : Regs), r src = (k : Int) →
      (whileNZ src (seq (blkDec src) (seq (blkInc dst) (blkInc tmp)))).Halts r
        (((r.set src 0).set dst (r dst + k)).set tmp (r tmp + k)) := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have heq : (((r.set src 0).set dst (r dst + (0 : Nat))).set tmp (r tmp + (0 : Nat))) = r := by
        funext a
        by_cases h1 : a = tmp
        · subst h1; simp [Regs.set]
        · by_cases h2 : a = dst
          · subst h2; simp [Regs.set, h1]
          · by_cases h3 : a = src
            · subst h3; simp [Regs.set, h1, h2, hr]
            · simp [Regs.set, h1, h2, h3]
      rw [heq]
      exact whileNZ_exit hr
    | succ j ih =>
      intro r hr
      have hnz : r src ≠ 0 := by omega
      have hb := seq_halts (blkDec_halts src r) (seq_halts (blkInc_halts dst _) (blkInc_halts tmp _))
      let r' := (((r.set src (r src - 1)).set dst ((r.set src (r src - 1)) dst + 1)).set tmp
        (((r.set src (r src - 1)).set dst ((r.set src (r src - 1)) dst + 1)) tmp + 1))
      have hr's : r' src = (j : Int) := by simp [r', Regs.set, hst, hsd, hr]
      have hrec := ih r' hr's
      have hfin : (((r'.set src 0).set dst (r' dst + (j : Int))).set tmp (r' tmp + (j : Int))) =
          (((r.set src 0).set dst (r dst + ((j + 1 : Nat) : Int))).set tmp (r tmp + ((j + 1 : Nat) : Int))) := by
        funext a
        by_cases h1 : a = tmp
        · subst h1; simp [r', Regs.set, hst.symm, hdt.symm]; omega
        · by_cases h2 : a = dst
          · subst h2; simp [r', Regs.set, h1, hsd.symm]; omega
          · by_cases h3 : a = src
            · subst h3; simp [r', Regs.set, h1, h2]
            · simp [r', Regs.set, h1, h2, h3]
      rw [hfin] at hrec
      exact whileNZ_step_halts hnz hb hrec
  have s2 := hloop v r1 (by simp [r1, hsd, hs])
  let r2 := (((r1.set src 0).set dst (r1 dst + (v : Int))).set tmp (r1 tmp + (v : Int)))
  have s3 := blkMoveAdd_halts hst.symm v r2 (by simp [r2, r1, hdt.symm, ht])
  have hfin : (r2.set tmp 0).set src (r2 src + (v : Int)) = regs.set dst (v : Int) := by
    funext a
    by_cases h1 : a = src
    · subst h1; simp [r2, r1, Regs.set, hst, hsd, hs]
    · by_cases h2 : a = tmp
      · subst h2; simp [r2, Regs.set, h1, hdt.symm, ht]
      · by_cases h3 : a = dst
        · subst h3; simp [r2, r1, Regs.set, h1, h2]
        · simp [r2, r1, Regs.set, h1, h2, h3]
  rw [hfin] at s3
  exact seq_halts s1 (seq_halts s2 s3)

end RMBlock

/-! ## 3. Compiling Kleene Partial Recursive Functions to Register Machines -/

open RMBlock

/-- Sequentially compose `m` blocks indexed by `Fin m`. -/
def seqAll : (m : Nat) → (Fin m → RMBlock) → RMBlock
  | 0, _ => blkSkip
  | m + 1, bs => seq (seqAll m (fun i => bs i.castSucc)) (bs (Fin.last m))

/-- Clear `m` consecutive registers `base, base + 1, ..., base + m - 1`. -/
def clearRange (base : Nat) : Nat → RMBlock
  | 0 => blkSkip
  | m + 1 => seq (clearRange base m) (blkClear (base + m))

/-- Compile any `k`-ary Kleene partial recursive code `c` into a register-machine block
    reading `inRegs`, writing `outReg` (distinct from `inRegs`), and using clean scratch `≥ scratch`. -/
def compileCode : {k : Nat} → PartrecCode k → (Fin k → Nat) → Nat → Nat → RMBlock
  | _, .zero, _, outReg, _ =>
    blkClear outReg
  | _, .succ, inRegs, outReg, scratch =>
    seq (blkCopy (inRegs 0) outReg scratch) (blkInc outReg)
  | _, .proj i, inRegs, outReg, scratch =>
    blkCopy (inRegs i) outReg scratch
  | _, @PartrecCode.comp _ m f gs, inRegs, outReg, scratch =>
    let evalGs := seqAll m (fun j => compileCode (gs j) inRegs (scratch + j.val) (scratch + m))
    let evalF := compileCode f (fun j => scratch + j.val) outReg (scratch + m)
    seq evalGs (seq evalF (clearRange scratch m))
  | _, .prec f g, inRegs, outReg, scratch =>
    let cnt := scratch
    let rem := scratch + 1
    let acc := scratch + 2
    let tmp := scratch + 3
    let sc  := scratch + 4
    let tailIn := fun i => inRegs i.succ
    let gIn : Fin (_ + 2) → Nat := fun i =>
      Fin.cases cnt (fun j => Fin.cases acc tailIn j) i
    let initRem := blkCopy (inRegs 0) rem sc
    let initAcc := compileCode f tailIn acc sc
    let stepBody :=
      seq (compileCode g gIn tmp sc)
        (seq (blkClear acc)
          (seq (blkMoveAdd tmp acc)
            (seq (blkInc cnt) (blkDec rem))))
    let finish := seq (blkClear outReg) (seq (blkMoveAdd acc outReg) (blkClear cnt))
    seq initRem (seq initAcc (seq (whileNZ rem stepBody) finish))
  | _, .rfind f, inRegs, outReg, scratch =>
    let cand := scratch
    let res  := scratch + 1
    let flag := scratch + 2
    let sc   := scratch + 3
    let fIn : Fin (_ + 1) → Nat := fun i => Fin.cases cand inRegs i
    let loopBody :=
      seq (compileCode f fIn res sc)
        (ifNZ res (seq (blkClear res) (blkInc cand)) (blkDec flag))
    let finish := seq (blkClear outReg) (blkMoveAdd cand outReg)
    seq (blkInc flag) (seq (whileNZ flag loopBody) finish)

/-- Well-formedness of `clearRange`. -/
theorem clearRange_wf (base : Nat) (hb : 1 ≤ base) (m : Nat) : (clearRange base m).wf := by
  induction m with
  | zero => exact blkSkip_wf
  | succ j ih => exact seq_wf ih (blkClear_wf (by omega))

/-- Execution of `clearRange`: clears nonnegative registers `base .. base + m - 1`. -/
theorem clearRange_halts (base : Nat) (m : Nat) (regs : Regs)
    (hnn : ∀ j : Nat, j < m → ∃ v : Nat, regs (base + j) = (v : Int)) :
    (clearRange base m).Halts regs (fun r => if base ≤ r ∧ r < base + m then 0 else regs r) := by
  induction m generalizing regs with
  | zero =>
    have heq : (fun r => if base ≤ r ∧ r < base + 0 then 0 else regs r) = regs := by
      funext r; simp; omega
    rw [heq]
    exact blkSkip_halts regs
  | succ j ih =>
    have s1 := ih regs (fun idx hidx => hnn idx (by omega))
    let r1 : Regs := fun r => if base ≤ r ∧ r < base + j then 0 else regs r
    rcases hnn j (by omega) with ⟨vj, hvj⟩
    have hr1j : r1 (base + j) = (vj : Int) := by
      simp [r1, hvj]
    have s2 := blkClear_halts (base + j) vj r1 hr1j
    have hfin : r1.set (base + j) 0 =
        (fun r => if base ≤ r ∧ r < base + (j + 1) then 0 else regs r) := by
      funext r
      by_cases heq : r = base + j
      · subst heq; simp [Regs.set]
      · by_cases hlt : base ≤ r ∧ r < base + j
        · simp [Regs.set, r1, heq, hlt]; omega
        · simp [Regs.set, r1, heq, hlt]; omega
    rw [hfin] at s2
    exact seq_halts s1 s2

theorem seqAll_wf : ∀ (m : Nat) (bs : Fin m → RMBlock),
    (∀ j, (bs j).wf) → (seqAll m bs).wf := by
  intro m
  induction m with
  | zero => intro _ _; exact blkSkip_wf
  | succ j ih =>
    intro bs hwf
    exact seq_wf (ih _ (fun i => hwf i.castSucc)) (hwf (Fin.last j))

/-- Well-formedness of `compileCode`. -/
theorem compileCode_wf :
    ∀ {k : Nat} (c : PartrecCode k) (inRegs : Fin k → Nat) (outReg scratch : Nat),
      (∀ i, 1 ≤ inRegs i) → 1 ≤ outReg → 1 ≤ scratch →
      (compileCode c inRegs outReg scratch).wf := by
  intro k c
  induction c with
  | zero =>
    intro inRegs outReg scratch _ hout _
    exact blkClear_wf hout
  | succ =>
    intro inRegs outReg scratch hin hout hsc
    exact seq_wf (blkCopy_wf (hin 0) hout hsc) (blkInc_wf hout)
  | proj i =>
    intro inRegs outReg scratch hin hout hsc
    exact blkCopy_wf (hin i) hout hsc
  | @comp k m f gs ih_f ih_gs =>
    intro inRegs outReg scratch hin hout hsc
    apply seq_wf
    · exact seqAll_wf m _ (fun j => ih_gs j inRegs (scratch + j.val) (scratch + m) hin (by omega) (by omega))
    · apply seq_wf
      · exact ih_f (fun j => scratch + j.val) outReg (scratch + m) (fun _ => by omega) hout (by omega)
      · exact clearRange_wf scratch hsc m
  | prec f g ih_f ih_g =>
    intro inRegs outReg scratch hin hout hsc
    apply seq_wf (blkCopy_wf (hin 0) (by omega) (by omega))
    apply seq_wf (ih_f (fun i => inRegs i.succ) (scratch + 2) (scratch + 4)
      (fun i => hin i.succ) (by omega) (by omega))
    apply seq_wf
    · apply whileNZ_wf (by omega)
      apply seq_wf
      · apply ih_g
        · intro i
          refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => hin l.succ) j) i
          · simp only [Fin.cases_zero]; omega
          · simp only [Fin.cases_succ, Fin.cases_zero]; omega
        · omega
        · omega
      · exact seq_wf (blkClear_wf (by omega))
          (seq_wf (blkMoveAdd_wf (by omega) (by omega))
            (seq_wf (blkInc_wf (by omega)) (blkDec_wf (by omega))))
    · exact seq_wf (blkClear_wf hout)
        (seq_wf (blkMoveAdd_wf (by omega) hout) (blkClear_wf (by omega)))
  | rfind f ih_f =>
    intro inRegs outReg scratch hin hout hsc
    apply seq_wf (blkInc_wf (by omega))
    apply seq_wf
    · apply whileNZ_wf (by omega)
      apply seq_wf
      · apply ih_f
        · intro i
          refine Fin.cases ?_ (fun j => hin j) i
          simp only [Fin.cases_zero]; omega
        · omega
        · omega
      · exact ifNZ_wf (by omega) (seq_wf (blkClear_wf (by omega)) (blkInc_wf (by omega)))
          (blkDec_wf (by omega))
    · exact seq_wf (blkClear_wf hout) (blkMoveAdd_wf (by omega) hout)

/-- Clean register precondition for running `compileCode c inRegs outReg scratch`. -/
def CleanState {k : Nat} (inRegs : Fin k → Nat) (outReg scratch : Nat)
    (args : Fin k → Nat) (regs : Regs) : Prop :=
  (∀ i : Fin k, regs (inRegs i) = (args i : Int)) ∧
  (∃ d : Nat, regs outReg = (d : Int)) ∧
  (∀ r : Nat, scratch ≤ r → regs r = 0)

/-- Layout precondition on register assignments. -/
def ValidLayout {k : Nat} (inRegs : Fin k → Nat) (outReg scratch : Nat) : Prop :=
  (∀ i : Fin k, 1 ≤ inRegs i ∧ inRegs i < scratch ∧ inRegs i ≠ outReg) ∧
  1 ≤ outReg ∧ outReg < scratch

/-- Master compiler correctness theorem (halting + divergence):
    For every `PartrecCode c`, valid register layout, and clean state:
    1. If `PartrecEval c args y`, then `compileCode c` halts with `regs.set outReg y`
       (leaving all other registers `< scratch` unchanged and all scratch `≥ scratch` zero!).
    2. If `¬ ∃ y, PartrecEval c args y`, then `compileCode c` diverges! -/
theorem compileCode_correct :
    ∀ {k : Nat} (c : PartrecCode k) (inRegs : Fin k → Nat) (outReg scratch : Nat)
      (args : Fin k → Nat) (regs : Regs),
      ValidLayout inRegs outReg scratch →
      CleanState inRegs outReg scratch args regs →
      (∀ y : Nat, PartrecEval c args y →
        (compileCode c inRegs outReg scratch).Halts regs (regs.set outReg (y : Int))) ∧
      ((¬ ∃ y : Nat, PartrecEval c args y) →
        (compileCode c inRegs outReg scratch).Diverges regs) := by
  intro k c
  induction c with
  | zero =>
    intro inRegs outReg scratch args regs hlay hcl
    constructor
    · intro y hy
      cases hy
      rcases hcl.2.1 with ⟨d, hd⟩
      exact blkClear_halts outReg d regs hd
    · intro hdiv
      exfalso
      exact hdiv ⟨0, .zero args⟩
  | succ =>
    intro inRegs outReg scratch args regs hlay hcl
    constructor
    · intro y hy
      cases hy
      have h0 := hlay.1 0
      have hout := hlay.2.2
      rcases hcl.2.1 with ⟨d, hd⟩
      have s1 := blkCopy_halts h0.2.2 (by omega) (by omega) (args 0) d regs
        (hcl.1 0) hd (hcl.2.2 scratch (Nat.le_refl scratch))
      have s2 := blkInc_halts outReg (regs.set outReg (args 0 : Int))
      rw [Regs.set_set_self, Regs.set_self] at s2
      have hsum : ((args 0 : Int) + 1) = ((args 0 + 1 : Nat) : Int) := by omega
      rw [hsum] at s2
      exact seq_halts s1 s2
    · intro hdiv
      exfalso
      exact hdiv ⟨args 0 + 1, .succ args⟩
  | proj i =>
    intro inRegs outReg scratch args regs hlay hcl
    constructor
    · intro y hy
      cases hy
      have hi := hlay.1 i
      have hout := hlay.2.2
      rcases hcl.2.1 with ⟨d, hd⟩
      exact blkCopy_halts hi.2.2 (by omega) (by omega) (args i) d regs
        (hcl.1 i) hd (hcl.2.2 scratch (Nat.le_refl scratch))
    · intro hdiv
      exfalso
      exact hdiv ⟨args i, .proj i args⟩
  | @comp k m f gs ih_f ih_gs =>
    intro inRegs outReg scratch args regs hlay hcl
    -- Helper: prefix evaluation of `gs 0 .. gs (n - 1)` when all `j < n` converge
    have hlist_halts : ∀ (n : Nat) (hn : n ≤ m) (ys : Fin m → Nat),
        (∀ j : Fin m, j.val < n → PartrecEval (gs j) args (ys j)) →
        (seqAll n (fun i => compileCode (gs ⟨i.val, by omega⟩) inRegs (scratch + i.val) (scratch + m))).Halts
          regs (fun r => if h : scratch ≤ r ∧ r < scratch + n then (ys ⟨r - scratch, by omega⟩ : Int) else regs r) := by
      intro n
      induction n with
      | zero =>
        intro _ ys _
        have heq : (fun r => if h : scratch ≤ r ∧ r < scratch + 0 then (ys ⟨r - scratch, by omega⟩ : Int) else regs r) = regs := by
          funext r; simp; omega
        rw [heq]
        exact blkSkip_halts regs
      | succ j ih =>
        intro hj ys hev
        have s1 := ih (by omega) ys (fun idx hidx => hev idx (by omega))
        let r1 : Regs := fun r => if h : scratch ≤ r ∧ r < scratch + j then (ys ⟨r - scratch, by omega⟩ : Int) else regs r
        have hlay_j : ValidLayout inRegs (scratch + j) (scratch + m) := by
          refine ⟨fun i => ?_, by have := hlay.2.1; have := hlay.2.2; omega, by omega⟩
          have hi := hlay.1 i
          exact ⟨hi.1, by omega, by omega⟩
        have hcl_j : CleanState inRegs (scratch + j) (scratch + m) args r1 := by
          refine ⟨fun i => ?_, ⟨0, ?_⟩, fun r hr => ?_⟩
          · have hi := hlay.1 i
            have hnot : ¬ (scratch ≤ inRegs i ∧ inRegs i < scratch + j) := by omega
            simp [r1, hnot, hcl.1 i]
          · simp [r1, hcl.2.2 (scratch + j) (by omega)]
          · have hnot : ¬ (scratch ≤ r ∧ r < scratch + j) := by omega
            simp [r1, hnot, hcl.2.2 r (by omega)]
        have s2 := (ih_gs ⟨j, by omega⟩ inRegs (scratch + j) (scratch + m) args r1 hlay_j hcl_j).1
          (ys ⟨j, by omega⟩) (hev ⟨j, by omega⟩ (by dsimp only; omega))
        have hfin : r1.set (scratch + j) (ys ⟨j, by omega⟩ : Int) =
            (fun r => if h : scratch ≤ r ∧ r < scratch + (j + 1) then (ys ⟨r - scratch, by omega⟩ : Int) else regs r) := by
          funext r
          by_cases heq : r = scratch + j
          · subst heq
            have hcond : scratch ≤ scratch + j ∧ scratch + j < scratch + (j + 1) := by omega
            simp [Regs.set_self, hcond]
          · by_cases hlt : scratch ≤ r ∧ r < scratch + j
            · have hcond : scratch ≤ r ∧ r < scratch + (j + 1) := by omega
              simp [Regs.set, r1, heq, hlt, hcond]
            · have hcond : ¬ (scratch ≤ r ∧ r < scratch + (j + 1)) := by omega
              simp [Regs.set, r1, heq, hlt, hcond]
        rw [hfin] at s2
        exact seq_halts s1 s2
    constructor
    · -- Halting case
      intro y hy
      cases hy with
      | @comp _ _ _ _ _ ys _ hgs hf =>
        have s1 := hlist_halts m (Nat.le_refl m) ys (fun j _ => hgs j)
        let r1 : Regs := fun r => if h : scratch ≤ r ∧ r < scratch + m then (ys ⟨r - scratch, by omega⟩ : Int) else regs r
        have hlay_f : ValidLayout (fun j : Fin m => scratch + j.val) outReg (scratch + m) := by
          refine ⟨fun j => ?_, hlay.2.1, by have := hlay.2.2; omega⟩
          have := hlay.2.1; have := hlay.2.2; have := j.isLt
          exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        have hcl_f : CleanState (fun j : Fin m => scratch + j.val) outReg (scratch + m) ys r1 := by
          refine ⟨fun j => ?_, ?_, fun r hr => ?_⟩
          · have hcond : scratch ≤ scratch + j.val ∧ scratch + j.val < scratch + m := by
              have := j.isLt; omega
            simp [r1, hcond]
          · rcases hcl.2.1 with ⟨d, hd⟩
            have hnot : ¬ (scratch ≤ outReg ∧ outReg < scratch + m) := by
              have := hlay.2.2; omega
            exact ⟨d, by simp [r1, hnot, hd]⟩
          · have hnot : ¬ (scratch ≤ r ∧ r < scratch + m) := by omega
            simp [r1, hnot, hcl.2.2 r (by omega)]
        have s2 := (ih_f (fun j => scratch + j.val) outReg (scratch + m) ys r1 hlay_f hcl_f).1 y hf
        let r2 := r1.set outReg (y : Int)
        have s3 := clearRange_halts scratch m r2 (fun j hj => by
          have hne : scratch + j ≠ outReg := by have := hlay.2.2; omega
          have hcond : scratch ≤ scratch + j ∧ scratch + j < scratch + m := by omega
          exact ⟨ys ⟨j, hj⟩, by simp [r2, r1, hne, hcond]⟩)
        have hfin : (fun r => if scratch ≤ r ∧ r < scratch + m then 0 else r2 r) =
            regs.set outReg (y : Int) := by
          funext r
          by_cases hrange : scratch ≤ r ∧ r < scratch + m
          · have hne : r ≠ outReg := by have := hlay.2.2; omega
            simp [hrange, Regs.set, hne, hcl.2.2 r hrange.1]
          · by_cases hout : r = outReg
            · subst hout; simp [hrange, r2, Regs.set]
            · simp [hrange, r2, r1, Regs.set, hout]
        rw [hfin] at s3
        exact seq_halts s1 (seq_halts s2 s3)
    · -- Divergence case
      intro hdiv
      by_cases hall : ∀ j : Fin m, ∃ v : Nat, PartrecEval (gs j) args v
      · -- All `gs j` halt with some `ys j`, so `f ys` must diverge!
        let ys : Fin m → Nat := fun j => Classical.choose (hall j)
        have hgs : ∀ j : Fin m, PartrecEval (gs j) args (ys j) :=
          fun j => Classical.choose_spec (hall j)
        have hf_div : ¬ ∃ y : Nat, PartrecEval f ys y := by
          intro ⟨y, hy⟩
          exact hdiv ⟨y, .comp hgs hy⟩
        have s1 := hlist_halts m (Nat.le_refl m) ys (fun j _ => hgs j)
        let r1 : Regs := fun r => if h : scratch ≤ r ∧ r < scratch + m then (ys ⟨r - scratch, by omega⟩ : Int) else regs r
        have hlay_f : ValidLayout (fun j : Fin m => scratch + j.val) outReg (scratch + m) := by
          refine ⟨fun j => ?_, hlay.2.1, by have := hlay.2.2; omega⟩
          have := hlay.2.1; have := hlay.2.2; have := j.isLt
          exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        have hcl_f : CleanState (fun j : Fin m => scratch + j.val) outReg (scratch + m) ys r1 := by
          refine ⟨fun j => ?_, ?_, fun r hr => ?_⟩
          · have hcond : scratch ≤ scratch + j.val ∧ scratch + j.val < scratch + m := by
              have := j.isLt; omega
            simp [r1, hcond]
          · rcases hcl.2.1 with ⟨d, hd⟩
            have hnot : ¬ (scratch ≤ outReg ∧ outReg < scratch + m) := by
              have := hlay.2.2; omega
            exact ⟨d, by simp [r1, hnot, hd]⟩
          · have hnot : ¬ (scratch ≤ r ∧ r < scratch + m) := by omega
            simp [r1, hnot, hcl.2.2 r (by omega)]
        have s2 := (ih_f (fun j => scratch + j.val) outReg (scratch + m) ys r1 hlay_f hcl_f).2 hf_div
        exact seq_diverges_right s1 (seq_diverges_left s2)
      · -- Some `gs j` diverges; take the least `j0 < m` where `gs j0` diverges!
        have hex : ∃ (n : Nat) (hnm : n < m), ¬ ∃ v : Nat, PartrecEval (gs ⟨n, hnm⟩) args v := by
          have : ∃ j : Fin m, ¬ ∃ v : Nat, PartrecEval (gs j) args v :=
            Classical.not_forall.mp hall
          rcases this with ⟨j, hj⟩
          exact ⟨j.val, j.isLt, hj⟩
        have hleast : ∀ bound : Nat, (∃ (n : Nat) (_ : n < bound) (hnm : n < m),
            ¬ ∃ v, PartrecEval (gs ⟨n, hnm⟩) args v) →
            ∃ (n0 : Nat) (hn0 : n0 < m),
              (∀ (j : Nat) (hjm : j < m), j < n0 → ∃ v, PartrecEval (gs ⟨j, hjm⟩) args v) ∧
              (¬ ∃ v, PartrecEval (gs ⟨n0, hn0⟩) args v) := by
          intro bound
          induction bound with
          | zero => intro ⟨n, hn, _⟩; omega
          | succ b ih =>
            intro ⟨n, hn, hnm, hnd⟩
            by_cases hprev : ∃ (n' : Nat) (_ : n' < b) (hn'm : n' < m), ¬ ∃ v, PartrecEval (gs ⟨n', hn'm⟩) args v
            · exact ih hprev
            · refine ⟨n, hnm, ?_, hnd⟩
              intro j hjm hj
              have hjb : j < b := by omega
              exact Classical.byContradiction (fun h => hprev ⟨j, hjb, hjm, h⟩)
        rcases hleast m (by rcases hex with ⟨n, hnm, hnd⟩; exact ⟨n, hnm, hnm, hnd⟩) with
          ⟨n0, hn0, hpre, hnd0⟩
        -- Show `seqAll` diverges at index `n0`
        have hdiv_list : ∀ (n : Nat) (hn : n ≤ m), n0 < n →
            (seqAll n (fun i => compileCode (gs ⟨i.val, by omega⟩) inRegs (scratch + i.val) (scratch + m))).Diverges regs := by
          intro n
          induction n with
          | zero => intro _ hlt; omega
          | succ j ih =>
            intro hj hlt
            by_cases hlt' : n0 < j
            · exact seq_diverges_left (ih (by omega) hlt')
            · have heq : j = n0 := by omega
              subst j
              let ys : Fin m → Nat := fun idx =>
                if h : idx.val < n0 then Classical.choose (hpre idx.val idx.isLt h) else 0
              have hys : ∀ idx : Fin m, idx.val < n0 → PartrecEval (gs idx) args (ys idx) := by
                intro idx hidx
                simp only [ys, hidx, ↓reduceDIte]
                exact Classical.choose_spec (hpre idx.val idx.isLt hidx)
              have s1 := hlist_halts n0 (by omega) ys hys
              let r1 : Regs := fun r => if h : scratch ≤ r ∧ r < scratch + n0 then (ys ⟨r - scratch, by omega⟩ : Int) else regs r
              have hlay_j : ValidLayout inRegs (scratch + n0) (scratch + m) := by
                refine ⟨fun i => ?_, by have := hlay.2.1; have := hlay.2.2; omega, by omega⟩
                have hi := hlay.1 i
                exact ⟨hi.1, by omega, by omega⟩
              have hcl_j : CleanState inRegs (scratch + n0) (scratch + m) args r1 := by
                refine ⟨fun i => ?_, ⟨0, ?_⟩, fun r hr => ?_⟩
                · have hi := hlay.1 i
                  have hnot : ¬ (scratch ≤ inRegs i ∧ inRegs i < scratch + n0) := by omega
                  simp [r1, hnot, hcl.1 i]
                · simp [r1, hcl.2.2 (scratch + n0) (by omega)]
                · have hnot : ¬ (scratch ≤ r ∧ r < scratch + n0) := by omega
                  simp [r1, hnot, hcl.2.2 r (by omega)]
              have s2 := (ih_gs ⟨n0, hn0⟩ inRegs (scratch + n0) (scratch + m) args r1 hlay_j hcl_j).2 hnd0
              exact seq_diverges_right s1 s2
        exact seq_diverges_left (hdiv_list m (Nat.le_refl m) hn0)
  | @prec k' f g ih_f ih_g =>
    intro inRegs outReg scratch args regs hlay hcl
    let cnt := scratch
    let rem := scratch + 1
    let acc := scratch + 2
    let tmp := scratch + 3
    let sc  := scratch + 4
    let tailIn : Fin k' → Nat := fun i => inRegs i.succ
    let gIn : Fin (_ + 2) → Nat := fun i =>
      Fin.cases cnt (fun j => Fin.cases acc tailIn j) i
    let stepBody :=
      seq (compileCode g gIn tmp sc)
        (seq (blkClear acc)
          (seq (blkMoveAdd tmp acc)
            (seq (blkInc cnt) (blkDec rem))))
    let finish := seq (blkClear outReg) (seq (blkMoveAdd acc outReg) (blkClear cnt))
    -- Step 1: copy `inRegs 0` -> `rem`
    have h0 := hlay.1 0
    have s_rem : (blkCopy (inRegs 0) rem sc).Halts regs (regs.set rem (args 0 : Int)) :=
      blkCopy_halts (by omega) (by omega) (by omega) (args 0) 0 regs
        (hcl.1 0) (hcl.2.2 rem (by omega)) (hcl.2.2 sc (by omega))
    let r_rem := regs.set rem (args 0 : Int)
    have hlay_f : ValidLayout tailIn acc sc := by
      refine ⟨fun i => ?_, by omega, by omega⟩
      have hi := hlay.1 i.succ
      exact ⟨hi.1, by dsimp only [tailIn, sc]; omega, by dsimp only [tailIn, acc]; omega⟩
    have hcl_f : CleanState tailIn acc sc (finTail args) r_rem := by
      refine ⟨fun i => ?_, ⟨0, ?_⟩, fun r hr => ?_⟩
      · have hi := hlay.1 i.succ
        have hne : inRegs i.succ ≠ rem := by omega
        simp [r_rem, tailIn, hne, hcl.1 i.succ, finTail]
      · have hne : acc ≠ rem := by omega
        simp [r_rem, hne, hcl.2.2 acc (by omega)]
      · have hne : r ≠ rem := by omega
        simp [r_rem, hne, hcl.2.2 r (by omega)]
    -- Helper: layout and clean state for `g` at loop state `(c, r, a)`
    have hlay_g : ValidLayout gIn tmp sc := by
      have hsc_pos : 1 ≤ scratch := by have := hlay.2.1; have := hlay.2.2; omega
      refine ⟨fun i => ?_, by omega, by omega⟩
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
      · simp only [gIn, Fin.cases_zero]; exact ⟨by omega, by omega, by omega⟩
      · simp only [gIn, Fin.cases_succ, Fin.cases_zero]; exact ⟨by omega, by omega, by omega⟩
      · have hl := hlay.1 l.succ
        simp only [gIn, tailIn, Fin.cases_succ]
        exact ⟨hl.1, by omega, by omega⟩
    let loopState (c_val rem_val acc_val : Nat) : Regs :=
      ((regs.set cnt (c_val : Int)).set rem (rem_val : Int)).set acc (acc_val : Int)
    have hcl_g : ∀ c_val rem_val acc_val : Nat,
        CleanState gIn tmp sc (finCons c_val (finCons acc_val (finTail args)))
          (loopState c_val rem_val acc_val) := by
      intro c_val rem_val acc_val
      refine ⟨fun i => ?_, ⟨0, ?_⟩, fun r hr => ?_⟩
      · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
        · simp [gIn, loopState, Regs.set, cnt, rem, acc]
        · simp only [gIn, finCons, Fin.cases_succ, Fin.cases_zero]
          simp [loopState]
        · have hl := hlay.1 l.succ
          have h1 : inRegs l.succ ≠ acc := by omega
          have h2 : inRegs l.succ ≠ rem := by omega
          have h3 : inRegs l.succ ≠ cnt := by omega
          simp [gIn, tailIn, loopState, Regs.set, h1, h2, h3, hcl.1 l.succ, finTail]
      · have h1 : tmp ≠ acc := by omega
        have h2 : tmp ≠ rem := by omega
        have h3 : tmp ≠ cnt := by omega
        simp [loopState, Regs.set, h1, h2, h3, hcl.2.2 tmp (by omega)]
      · have h1 : r ≠ acc := by omega
        have h2 : r ≠ rem := by omega
        have h3 : r ≠ cnt := by omega
        simp [loopState, Regs.set, h1, h2, h3, hcl.2.2 r (by omega)]
    have hstepBody_halts : ∀ (c_val rem_val acc_val next_val : Nat),
        PartrecEval g (finCons c_val (finCons acc_val (finTail args))) next_val →
        stepBody.Halts (loopState c_val (rem_val + 1) acc_val)
          (loopState (c_val + 1) rem_val next_val) := by
      intro c_val rem_val acc_val next_val hgev
      have sg := (ih_g gIn tmp sc _ (loopState c_val (rem_val + 1) acc_val) hlay_g
        (hcl_g c_val (rem_val + 1) acc_val)).1 next_val hgev
      let r1 := (loopState c_val (rem_val + 1) acc_val).set tmp (next_val : Int)
      have sc1 := blkClear_halts acc acc_val r1 (by simp [r1, loopState, Regs.set, acc, tmp])
      let r2 := r1.set acc 0
      have sm1 := blkMoveAdd_halts (src := tmp) (dst := acc) (by omega) next_val r2
        (by simp [r2, r1, Regs.set, acc, tmp])
      let r3 := (r2.set tmp 0).set acc (r2 acc + (next_val : Int))
      have si1 := blkInc_halts cnt r3
      let r4 := r3.set cnt (r3 cnt + 1)
      have sd1 := blkDec_halts rem r4
      have hfin : r4.set rem (r4 rem - 1) = loopState (c_val + 1) rem_val next_val := by
        funext a
        by_cases ha_rem : a = rem
        · subst ha_rem; simp [r4, r3, r2, r1, loopState, Regs.set, cnt, rem, acc, tmp]
        · by_cases ha_cnt : a = cnt
          · subst ha_cnt; simp [r4, r3, r2, r1, loopState, Regs.set, cnt, rem, acc, tmp]
          · by_cases ha_acc : a = acc
            · subst ha_acc; simp [r4, r3, r2, r1, loopState, Regs.set, cnt, rem, acc, tmp]
            · by_cases ha_tmp : a = tmp
              · subst ha_tmp; simp [r4, r3, r2, r1, loopState, Regs.set, cnt, rem, acc, tmp,
                  hcl.2.2 tmp (by omega)]
              · simp [r4, r3, r2, r1, loopState, Regs.set, ha_rem, ha_cnt, ha_acc, ha_tmp]
      rw [hfin] at sd1
      exact seq_halts sg (seq_halts sc1 (seq_halts sm1 (seq_halts si1 sd1)))
    have hfinish_halts : ∀ (c_val acc_val : Nat),
        finish.Halts (loopState c_val 0 acc_val) (regs.set outReg (acc_val : Int)) := by
      intro c_val acc_val
      rcases hcl.2.1 with ⟨d, hd⟩
      have h1 : outReg ≠ acc := by have := hlay.2.2; omega
      have h2 : outReg ≠ rem := by have := hlay.2.2; omega
      have h3 : outReg ≠ cnt := by have := hlay.2.2; omega
      have sc1 := blkClear_halts outReg d (loopState c_val 0 acc_val)
        (by simp [loopState, Regs.set, h1, h2, h3, hd])
      let r1 := (loopState c_val 0 acc_val).set outReg 0
      have sm1 := blkMoveAdd_halts (src := acc) (dst := outReg) h1.symm acc_val r1
        (by simp [r1, loopState, Regs.set, h1.symm])
      let r2 := (r1.set acc 0).set outReg (r1 outReg + (acc_val : Int))
      have sc2 := blkClear_halts cnt c_val r2
        (by simp [r2, r1, loopState, Regs.set, h3.symm, cnt, rem, acc])
      have hfin : r2.set cnt 0 = regs.set outReg (acc_val : Int) := by
        funext a
        by_cases ha_cnt : a = cnt
        · rw [ha_cnt]; simp [Regs.set, h3.symm, hcl.2.2 cnt (by omega)]
        · by_cases ha_out : a = outReg
          · subst ha_out; simp [r2, r1, Regs.set, ha_cnt]
          · by_cases ha_acc : a = acc
            · subst ha_acc; simp [r2, r1, Regs.set, ha_cnt, ha_out, hcl.2.2 acc (by omega)]
            · by_cases ha_rem : a = rem
              · subst ha_rem; simp [r2, r1, loopState, Regs.set, ha_cnt, ha_out, ha_acc,
                  hcl.2.2 rem (by omega)]
              · simp [r2, r1, loopState, Regs.set, ha_cnt, ha_out, ha_acc, ha_rem]
      rw [hfin] at sc2
      exact seq_halts sc1 (seq_halts sm1 sc2)
    -- Induction on `rem_val` for primitive recursion loop (halting + divergence)
    have hloop_halts : ∀ (rem_val c_val acc_val y : Nat),
        PartrecEval (.prec f g) (finCons c_val (finTail args)) acc_val →
        PartrecEval (.prec f g) (finCons (c_val + rem_val) (finTail args)) y →
        (whileNZ rem stepBody).Halts (loopState c_val rem_val acc_val)
          (loopState (c_val + rem_val) 0 y) := by
      intro rem_val
      induction rem_val with
      | zero =>
        intro c_val acc_val y hacc hy
        have heq : acc_val = y := PartrecEval.deterministic hacc (by simpa using hy)
        subst heq
        simpa using whileNZ_exit (body := stepBody) (r := rem) (regs := loopState c_val 0 acc_val)
          (by simp [loopState, Regs.set, rem, acc])
      | succ j ih =>
        intro c_val acc_val y hacc hy
        -- Extract intermediate values along `c_val, c_val + 1, ..., c_val + j + 1`
        have hex_next : ∀ d y', PartrecEval (.prec f g) (finCons (c_val + (d + 1)) (finTail args)) y' →
            ∃ next, PartrecEval g (finCons c_val (finCons acc_val (finTail args))) next ∧
              PartrecEval (.prec f g) (finCons (c_val + 1) (finTail args)) next := by
          intro d
          induction d with
          | zero =>
            intro y' hy'
            cases hy' with
            | prec_zero h0 _ => simp at h0
            | @prec_succ _ _ _ _ m r' _ hsucc hp hg =>
              simp only [finCons_zero] at hsucc
              have hm : m = c_val := Nat.succ.inj hsucc.symm
              subst m
              have ht : finTail (finCons (c_val + 1) (finTail args)) = finTail args := rfl
              rw [ht] at hp hg
              have hr := PartrecEval.deterministic hacc hp
              subst hr
              exact ⟨y', hg, .prec_succ rfl hacc hg⟩
          | succ d' ihd =>
            intro y' hy'
            cases hy' with
            | prec_zero h0 _ => simp at h0
            | @prec_succ _ _ _ _ m r' _ hsucc hp _ =>
              simp only [finCons_zero] at hsucc
              have hm : m = c_val + (d' + 1) := Nat.succ.inj hsucc.symm
              subst m
              have ht : finTail (finCons (c_val + (d' + 1 + 1)) (finTail args)) = finTail args := rfl
              rw [ht] at hp
              exact ihd _ hp
        rcases hex_next j y hy with ⟨next, hgev, hnext⟩
        have hnz : (loopState c_val (j + 1) acc_val) rem ≠ 0 := by
          simp [loopState, Regs.set, rem, acc]; omega
        have hs := hstepBody_halts c_val j acc_val next hgev
        have hy' : PartrecEval (.prec f g) (finCons ((c_val + 1) + j) (finTail args)) y := by
          have : (c_val + 1) + j = c_val + (j + 1) := by omega
          rwa [this]
        have hrec := ih (c_val + 1) next y hnext hy'
        have : (c_val + 1) + j = c_val + (j + 1) := by omega
        rw [this] at hrec
        exact whileNZ_step_halts hnz hs hrec
    have hloop_div : ∀ (rem_val c_val acc_val : Nat),
        PartrecEval (.prec f g) (finCons c_val (finTail args)) acc_val →
        (¬ ∃ y, PartrecEval (.prec f g) (finCons (c_val + rem_val) (finTail args)) y) →
        (whileNZ rem stepBody).Diverges (loopState c_val rem_val acc_val) := by
      intro rem_val
      induction rem_val with
      | zero =>
        intro c_val acc_val hacc hdiv
        exfalso
        exact hdiv ⟨acc_val, by simpa using hacc⟩
      | succ j ih =>
        intro c_val acc_val hacc hdiv
        have hnz : (loopState c_val (j + 1) acc_val) rem ≠ 0 := by
          simp [loopState, Regs.set, rem, acc]; omega
        by_cases hg_conv : ∃ next, PartrecEval g (finCons c_val (finCons acc_val (finTail args))) next
        · rcases hg_conv with ⟨next, hgev⟩
          have hnext : PartrecEval (.prec f g) (finCons (c_val + 1) (finTail args)) next :=
            .prec_succ rfl hacc hgev
          have hs := hstepBody_halts c_val j acc_val next hgev
          have hdiv' : ¬ ∃ y, PartrecEval (.prec f g) (finCons ((c_val + 1) + j) (finTail args)) y := by
            have : (c_val + 1) + j = c_val + (j + 1) := by omega
            rwa [this]
          exact whileNZ_step_diverges hnz hs (ih (c_val + 1) next hnext hdiv')
        · have sg_div := (ih_g gIn tmp sc _ (loopState c_val (j + 1) acc_val) hlay_g
            (hcl_g c_val (j + 1) acc_val)).2 hg_conv
          exact whileNZ_diverges_body hnz (seq_diverges_left sg_div)
    have hinit_eq : ∀ r0 : Nat, r_rem.set acc (r0 : Int) = loopState 0 (args 0) r0 := by
      intro r0
      funext a
      by_cases ha_acc : a = acc
      · subst ha_acc; simp [loopState, Regs.set]
      · by_cases ha_rem : a = rem
        · subst ha_rem; simp [r_rem, loopState, Regs.set, ha_acc]
        · by_cases ha_cnt : a = cnt
          · rw [ha_cnt]; simp [r_rem, loopState, Regs.set, hcl.2.2 cnt (by omega)]
          · simp [r_rem, loopState, Regs.set, ha_acc, ha_rem, ha_cnt]
    constructor
    · -- Halting case of `prec`
      intro y hy
      have hy_eta : PartrecEval (.prec f g) (finCons (0 + args 0) (finTail args)) y := by
        simpa [Nat.zero_add, finCons_eta] using hy
      -- Extract base `f (finTail args) = r0`
      have hbase : ∀ n y', PartrecEval (.prec f g) (finCons n (finTail args)) y' →
          ∃ r0, PartrecEval f (finTail args) r0 := by
        intro n
        induction n with
        | zero =>
          intro y' hy'
          cases hy' with
          | prec_zero _ hf => exact ⟨y', hf⟩
          | prec_succ h0 _ _ => simp at h0
        | succ m ihm =>
          intro y' hy'
          cases hy' with
          | prec_zero h0 _ => simp at h0
          | prec_succ hsucc hp _ =>
            simp only [finCons_zero] at hsucc
            have hm : _ = m := Nat.succ.inj hsucc.symm
            subst hm
            exact ihm _ hp
      rcases hbase (args 0) y (by simpa [finCons_eta] using hy) with ⟨r0, hf0⟩
      have s_f := (ih_f tailIn acc sc (finTail args) r_rem hlay_f hcl_f).1 r0 hf0
      rw [hinit_eq r0] at s_f
      have hacc0 : PartrecEval (.prec f g) (finCons 0 (finTail args)) r0 :=
        .prec_zero rfl hf0
      have s_loop := hloop_halts (args 0) 0 r0 y hacc0 hy_eta
      simp only [Nat.zero_add] at s_loop
      have s_fin := hfinish_halts (args 0) y
      exact seq_halts s_rem (seq_halts s_f (seq_halts s_loop s_fin))
    · -- Divergence case of `prec`
      intro hdiv
      by_cases hf_conv : ∃ r0, PartrecEval f (finTail args) r0
      · rcases hf_conv with ⟨r0, hf0⟩
        have s_f := (ih_f tailIn acc sc (finTail args) r_rem hlay_f hcl_f).1 r0 hf0
        rw [hinit_eq r0] at s_f
        have hacc0 : PartrecEval (.prec f g) (finCons 0 (finTail args)) r0 :=
          .prec_zero rfl hf0
        have hdiv' : ¬ ∃ y, PartrecEval (.prec f g) (finCons (0 + args 0) (finTail args)) y := by
          simpa [Nat.zero_add, finCons_eta] using hdiv
        have s_loop := hloop_div (args 0) 0 r0 hacc0 hdiv'
        exact seq_diverges_right s_rem (seq_diverges_right s_f (seq_diverges_left s_loop))
      · have s_f := (ih_f tailIn acc sc (finTail args) r_rem hlay_f hcl_f).2 hf_conv
        exact seq_diverges_right s_rem (seq_diverges_left s_f)
  | rfind f ih_f =>
    intro inRegs outReg scratch args regs hlay hcl
    let cand := scratch
    let res  := scratch + 1
    let flag := scratch + 2
    let sc   := scratch + 3
    let fIn : Fin (_ + 1) → Nat := fun i => Fin.cases cand inRegs i
    let loopBody :=
      seq (compileCode f fIn res sc)
        (ifNZ res (seq (blkClear res) (blkInc cand)) (blkDec flag))
    let finish := seq (blkClear outReg) (blkMoveAdd cand outReg)
    let rState (c_val f_val : Nat) : Regs :=
      (regs.set cand (c_val : Int)).set flag (f_val : Int)
    have hlay_f : ValidLayout fIn res sc := by
      refine ⟨fun i => ?_, by omega, by omega⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have := hlay.2.1; have := hlay.2.2
        simp only [fIn, Fin.cases_zero]
        exact ⟨by omega, by omega, by omega⟩
      · have hj := hlay.1 j
        simp only [fIn, Fin.cases_succ]
        exact ⟨by omega, by omega, by omega⟩
    have hcl_f : ∀ c_val : Nat,
        CleanState fIn res sc (finCons c_val args) (rState c_val 1) := by
      intro c_val
      refine ⟨fun i => ?_, ⟨0, ?_⟩, fun r hr => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [fIn, rState, Regs.set, cand, flag]
        · have hj := hlay.1 j
          have h1 : inRegs j ≠ flag := by omega
          have h2 : inRegs j ≠ cand := by omega
          simp [fIn, rState, Regs.set, h1, h2, hcl.1 j]
      · have h1 : res ≠ flag := by omega
        have h2 : res ≠ cand := by omega
        simp [rState, Regs.set, h1, h2, hcl.2.2 res (by omega)]
      · have h1 : r ≠ flag := by omega
        have h2 : r ≠ cand := by omega
        simp [rState, Regs.set, h1, h2, hcl.2.2 r (by omega)]
    -- Step 0: `blkInc flag` sets `rState 0 1`
    have s_init : (blkInc flag).Halts regs (rState 0 1) := by
      have s := blkInc_halts flag regs
      have heq : regs.set flag (regs flag + 1) = rState 0 1 := by
        funext a
        by_cases hf : a = flag
        · subst hf; simp [rState, Regs.set, hcl.2.2 flag (by omega)]
        · by_cases hc : a = cand
          · rw [hc]; simp [rState, Regs.set, cand, flag, hcl.2.2 cand (by omega)]
          · simp [rState, Regs.set, hf, hc]
      rwa [heq] at s
    -- One loop body step when `f (c_val, args) = v + 1` (nonzero)
    have hbody_pos : ∀ (c_val v : Nat),
        PartrecEval f (finCons c_val args) (v + 1) →
        loopBody.Halts (rState c_val 1) (rState (c_val + 1) 1) := by
      intro c_val v hv
      have sf := (ih_f fIn res sc (finCons c_val args) (rState c_val 1) hlay_f (hcl_f c_val)).1 (v + 1) hv
      let r1 := (rState c_val 1).set res ((v + 1 : Nat) : Int)
      have hnz : r1 res ≠ 0 := by simp [r1]; omega
      have sc1 := blkClear_halts res (v + 1) r1 (by simp [r1])
      let r2 := r1.set res 0
      have si1 := blkInc_halts cand r2
      have hfin : r2.set cand (r2 cand + 1) = rState (c_val + 1) 1 := by
        funext a
        by_cases ha_c : a = cand
        · subst ha_c; simp [r2, r1, rState, Regs.set, cand, res, flag]
        · by_cases ha_f : a = flag
          · subst ha_f; simp [r2, r1, rState, Regs.set, cand, res, flag]
          · by_cases ha_r : a = res
            · subst ha_r; simp [r2, r1, rState, Regs.set, cand, res, flag, hcl.2.2 res (by omega)]
            · simp [r2, r1, rState, Regs.set, ha_c, ha_f, ha_r]
      rw [hfin] at si1
      exact seq_halts sf (ifNZ_halts_nz hnz (seq_halts sc1 si1))
    -- One loop body step when `f (c_val, args) = 0` (found!)
    have hbody_zero : ∀ c_val : Nat,
        PartrecEval f (finCons c_val args) 0 →
        loopBody.Halts (rState c_val 1) (rState c_val 0) := by
      intro c_val h0
      have sf := (ih_f fIn res sc (finCons c_val args) (rState c_val 1) hlay_f (hcl_f c_val)).1 0 h0
      let r1 := (rState c_val 1).set res 0
      have hz : r1 res = 0 := by simp [r1]
      have sd := blkDec_halts flag r1
      have hfin : r1.set flag (r1 flag - 1) = rState c_val 0 := by
        funext a
        by_cases ha_f : a = flag
        · subst ha_f; simp [r1, rState, Regs.set, cand, res, flag]
        · by_cases ha_c : a = cand
          · subst ha_c; simp [r1, rState, Regs.set, cand, res, flag]
          · by_cases ha_r : a = res
            · subst ha_r; simp [r1, rState, Regs.set, cand, res, flag, hcl.2.2 res (by omega)]
            · simp [r1, rState, Regs.set, ha_f, ha_c, ha_r]
      rw [hfin] at sd
      exact seq_halts sf (ifNZ_halts_z hz sd)
    -- Finish block from `rState n 0` -> `regs.set outReg n`
    have hfinish : ∀ n : Nat, finish.Halts (rState n 0) (regs.set outReg (n : Int)) := by
      intro n
      rcases hcl.2.1 with ⟨d, hd⟩
      have h1 : outReg ≠ flag := by have := hlay.2.2; omega
      have h2 : outReg ≠ cand := by have := hlay.2.2; omega
      have sc1 := blkClear_halts outReg d (rState n 0) (by simp [rState, Regs.set, h1, h2, hd])
      let r1 := (rState n 0).set outReg 0
      have sm1 := blkMoveAdd_halts (src := cand) (dst := outReg) h2.symm n r1
        (by simp [r1, rState, Regs.set, h2.symm, cand, flag])
      have hfin : (r1.set cand 0).set outReg (r1 outReg + (n : Int)) = regs.set outReg (n : Int) := by
        funext a
        by_cases ha_o : a = outReg
        · subst ha_o; simp [r1, Regs.set]
        · by_cases ha_c : a = cand
          · rw [ha_c]; simp [r1, rState, Regs.set, hcl.2.2 cand (by omega)]
          · by_cases ha_f : a = flag
            · subst ha_f; simp [r1, rState, Regs.set, ha_o, ha_c, hcl.2.2 flag (by omega)]
            · simp [r1, rState, Regs.set, ha_o, ha_c, ha_f]
      rw [hfin] at sm1
      exact seq_halts sc1 sm1
    -- Helper: advance `k` iterations while all `m < k` give nonzero
    have hadvance : ∀ (k c : Nat),
        (∀ m, m < k → ∃ v, PartrecEval f (finCons (c + m) args) (v + 1)) →
        ∀ {r_end}, (whileNZ flag loopBody).Halts (rState (c + k) 1) r_end →
        (whileNZ flag loopBody).Halts (rState c 1) r_end := by
      intro k
      induction k with
      | zero => intro c _ r_end h; simpa using h
      | succ j ih =>
        intro c hpos r_end hend
        rcases hpos 0 (Nat.succ_pos j) with ⟨v, hv⟩
        simp only [Nat.add_zero] at hv
        have hnz : (rState c 1) flag ≠ 0 := by simp [rState]
        have hb := hbody_pos c v hv
        have hshift : c + 1 + j = c + (j + 1) := by omega
        have hrec := ih (c + 1) (fun m hm => by
          have : c + 1 + m = c + (m + 1) := by omega
          rw [this]; exact hpos (m + 1) (by omega)) (by rwa [hshift])
        exact whileNZ_step_halts hnz hb hrec
    constructor
    · -- Halting case of `rfind`
      intro n hn
      cases hn with
      | rfind vs hf0 hpos =>
        have hnz_n : (rState n 1) flag ≠ 0 := by simp [rState]
        have hlast : (whileNZ flag loopBody).Halts (rState n 1) (rState n 0) :=
          whileNZ_step_halts hnz_n (hbody_zero n hf0) (whileNZ_exit (by simp [rState]))
        have hloop : (whileNZ flag loopBody).Halts (rState 0 1) (rState n 0) :=
          hadvance n 0 (fun m hm => ⟨vs m, by simpa using hpos m hm⟩) (by simpa using hlast)
        exact seq_halts s_init (seq_halts hloop (hfinish n))
    · -- Divergence case of `rfind`
      intro hdiv
      have hno_zero : ∀ m, (∀ j, j < m → ∃ v, PartrecEval f (finCons j args) v) →
          ∀ j, j < m → ∃ v, PartrecEval f (finCons j args) (v + 1) := by
        intro m hall j hj
        induction j using Nat.strongRecOn with
        | ind j ihj =>
          rcases hall j hj with ⟨v, hv⟩
          cases v with
          | zero =>
            exfalso
            let vs : Nat → Nat := fun i =>
              if hi : i < j then Classical.choose (ihj i hi (by omega)) else 0
            have hvs : ∀ i, i < j → PartrecEval f (finCons i args) (vs i + 1) := by
              intro i hi
              simp only [vs, hi, ↓reduceDIte]
              exact Classical.choose_spec (ihj i hi (by omega))
            exact hdiv ⟨j, .rfind vs hv hvs⟩
          | succ v' => exact ⟨v', hv⟩
      by_cases hall : ∀ m : Nat, ∃ v : Nat, PartrecEval f (finCons m args) v
      · -- Every `f(m, args)` converges, hence every `f(m, args)` is nonzero → infinite loop!
        have hpos_all : ∀ m : Nat, ∃ v : Nat, PartrecEval f (finCons m args) (v + 1) :=
          fun m => hno_zero (m + 1) (fun j _ => hall j) m (by omega)
        have hloop_div : (whileNZ flag loopBody).Diverges (rState 0 1) := by
          apply whileNZ_diverges_inv (fun r => ∃ c : Nat, r = rState c 1)
          · rintro r ⟨c, rfl⟩
            refine ⟨by simp [rState], ?_⟩
            rcases hpos_all c with ⟨v, hv⟩
            exact ⟨rState (c + 1) 1, hbody_pos c v hv, c + 1, rfl⟩
          · exact ⟨0, rfl⟩
        exact seq_diverges_right s_init (seq_diverges_left hloop_div)
      · -- Some `f(m, args)` diverges: find the least such `m0`!
        have hex : ∃ m : Nat, ¬ ∃ v : Nat, PartrecEval f (finCons m args) v :=
          Classical.not_forall.mp hall
        rcases hex with ⟨M, hM⟩
        have hleast : ∀ bound : Nat, (∃ m, m ≤ bound ∧ ¬ ∃ v, PartrecEval f (finCons m args) v) →
            ∃ m0, (∀ j, j < m0 → ∃ v, PartrecEval f (finCons j args) v) ∧
              (¬ ∃ v, PartrecEval f (finCons m0 args) v) := by
          intro bound
          induction bound with
          | zero =>
            intro ⟨m, hm, hnd⟩
            have : m = 0 := by omega
            subst this
            exact ⟨0, fun j hj => by omega, hnd⟩
          | succ b ih =>
            intro ⟨m, hm, hnd⟩
            by_cases hprev : ∃ m', m' ≤ b ∧ ¬ ∃ v, PartrecEval f (finCons m' args) v
            · exact ih hprev
            · refine ⟨m, ?_, hnd⟩
              intro j hj
              exact Classical.byContradiction (fun h => hprev ⟨j, by omega, h⟩)
        rcases hleast M ⟨M, Nat.le_refl M, hM⟩ with ⟨m0, hpre, hnd0⟩
        have hpos_pre := hno_zero m0 hpre
        -- Show `whileNZ flag loopBody` diverges from `rState m0 1`, then step backwards to `rState 0 1`!
        have hdiv_at_m0 : (whileNZ flag loopBody).Diverges (rState m0 1) := by
          have hnz : (rState m0 1) flag ≠ 0 := by simp [rState]
          have sf_div := (ih_f fIn res sc (finCons m0 args) (rState m0 1) hlay_f (hcl_f m0)).2 hnd0
          exact whileNZ_diverges_body hnz (seq_diverges_left sf_div)
        have hadvance_div : ∀ (k c : Nat),
            (∀ m, m < k → ∃ v, PartrecEval f (finCons (c + m) args) (v + 1)) →
            (whileNZ flag loopBody).Diverges (rState (c + k) 1) →
            (whileNZ flag loopBody).Diverges (rState c 1) := by
          intro k
          induction k with
          | zero => intro c _ h; simpa using h
          | succ j ih =>
            intro c hpos hdivk
            rcases hpos 0 (Nat.succ_pos j) with ⟨v, hv⟩
            simp only [Nat.add_zero] at hv
            have hnz : (rState c 1) flag ≠ 0 := by simp [rState]
            have hb := hbody_pos c v hv
            have hshift : (c + 1) + j = c + (j + 1) := by omega
            have hrec := ih (c + 1) (fun m hm => by
              have : c + 1 + m = c + (m + 1) := by omega
              rw [this]; exact hpos (m + 1) (by omega)) (by rwa [hshift])
            exact whileNZ_step_diverges hnz hb hrec
        have hloop_div := hadvance_div m0 0 (fun m hm => by simpa using hpos_pre m hm)
          (by simpa using hdiv_at_m0)
        exact seq_diverges_right s_init (seq_diverges_left hloop_div)

/-! ## 4. Unary Entry Wrapper and Full Turing Completeness of Promo v1 -/

/-- Compile a unary Kleene partial recursive function `c : PartrecCode 1` into a well-formed
    Shepherdson-Sturgis register machine with input and output in `R₁`. -/
def compileUnaryBlock (c : PartrecCode 1) : RMBlock :=
  seq (blkCopy 1 2 3)
    (seq (blkClear 1)
      (seq (compileCode c (fun _ => 2) 1 3)
        (blkClear 2)))

def compileUnary (c : PartrecCode 1) : RMProg :=
  (compileUnaryBlock c).toProg

theorem compileUnary_wf (c : PartrecCode 1) : (compileUnary c).wf := by
  apply RMBlock.toProg_wf
  unfold compileUnaryBlock
  exact seq_wf (blkCopy_wf (by omega) (by omega) (by omega))
    (seq_wf (blkClear_wf (by omega))
      (seq_wf (compileCode_wf c (fun _ => 2) 1 3 (fun _ => by omega) (by omega) (by omega))
        (blkClear_wf (by omega))))

theorem compileUnary_halts (c : PartrecCode 1) (x y : Nat)
    (heval : PartrecEval c (fun _ => x) y) :
    RMHaltsWith (compileUnary c) (x : Int) (y : Int) := by
  unfold RMHaltsWith compileUnary rmInit
  let r0 := Regs.init (x : Int)
  have s1 := blkCopy_halts (src := 1) (dst := 2) (tmp := 3) (by decide) (by decide) (by decide)
    x 0 r0 (by simp [r0, Regs.init]) (by simp [r0, Regs.init]) (by simp [r0, Regs.init])
  let r1 := r0.set 2 (x : Int)
  have s2 := blkClear_halts 1 x r1 (by simp [r1, r0, Regs.init])
  let r2 := r1.set 1 0
  have hlay : ValidLayout (fun _ : Fin 1 => 2) 1 3 :=
    ⟨fun _ => ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by omega, by omega⟩
  have hcl : CleanState (fun _ : Fin 1 => 2) 1 3 (fun _ => x) r2 := by
    refine ⟨fun _ => by simp [r2, r1, Regs.set], ⟨0, by simp [r2]⟩, fun r hr => ?_⟩
    have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    simp [r2, r1, r0, Regs.set, Regs.init, h1, h2]
  have s3 := (compileCode_correct c (fun _ => 2) 1 3 (fun _ => x) r2 hlay hcl).1 y heval
  let r3 := r2.set 1 (y : Int)
  have s4 := blkClear_halts 2 x r3 (by simp [r3, r2, r1, Regs.set])
  refine ⟨r3.set 2 0, seq_halts s1 (seq_halts s2 (seq_halts s3 s4)), ?_⟩
  simp [r3, Regs.set]

theorem compileUnary_diverges (c : PartrecCode 1) (x : Nat)
    (hdiv : ¬ ∃ y : Nat, PartrecEval c (fun _ => x) y) :
    RMDiverges (compileUnary c) (x : Int) := by
  unfold RMDiverges compileUnary rmInit
  let r0 := Regs.init (x : Int)
  have s1 := blkCopy_halts (src := 1) (dst := 2) (tmp := 3) (by decide) (by decide) (by decide)
    x 0 r0 (by simp [r0, Regs.init]) (by simp [r0, Regs.init]) (by simp [r0, Regs.init])
  let r1 := r0.set 2 (x : Int)
  have s2 := blkClear_halts 1 x r1 (by simp [r1, r0, Regs.init])
  let r2 := r1.set 1 0
  have hlay : ValidLayout (fun _ : Fin 1 => 2) 1 3 :=
    ⟨fun _ => ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by omega, by omega⟩
  have hcl : CleanState (fun _ : Fin 1 => 2) 1 3 (fun _ => x) r2 := by
    refine ⟨fun _ => by simp [r2, r1, Regs.set], ⟨0, by simp [r2]⟩, fun r hr => ?_⟩
    have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    simp [r2, r1, r0, Regs.set, Regs.init, h1, h2]
  have s3 := (compileCode_correct c (fun _ => 2) 1 3 (fun _ => x) r2 hlay hcl).2 hdiv
  exact seq_diverges_right s1 (seq_diverges_right s2 (seq_diverges_left s3))

/-- Helper: `compileUnary c` always outputs a nonnegative integer when it halts on a natural input. -/
theorem compileUnary_nonneg (c : PartrecCode 1) (n : Nat) (out : Int)
    (hh : RMHaltsWith (compileUnary c) (n : Int) out) : 0 ≤ out := by
  by_cases hconv : ∃ y : Nat, PartrecEval c (fun _ => n) y
  · rcases hconv with ⟨y, hy⟩
    have hh' := compileUnary_halts c n y hy
    have hp1 := translate_halts (compileUnary_wf c) hh
    have hp2 := translate_halts (compileUnary_wf c) hh'
    have heq := haltsWith_unique hp1 hp2
    rw [heq]
    omega
  · exfalso
    have hp := translate_halts (compileUnary_wf c) hh
    have hd := translate_diverges (compileUnary_wf c) (compileUnary_diverges c n hconv)
    exact not_halts_and_diverges hp hd

/-- Explicit six-symbol xPromo compiler for unary partial recursive functions on `ℕ`. -/
def compileToPromoNat (c : PartrecCode 1) : String :=
  translate (compileUnary c)

/-- Explicit six-symbol xPromo compiler for unary partial computable functions on `ℤ`
    (acting on native signed Promo cells via `encodeInt`/`decodeInt`). -/
def compileToPromoInt (c : PartrecCode 1) : String :=
  translateSigned (compileUnary c)

/-- **Turing Completeness of Promo v1 (on `ℕ`)**:
    Every unary Kleene partial recursive function `c : PartrecCode 1` is computed by the
    six-symbol xPromo word `compileToPromoNat c`:
    - It halts on `(x : Int)` with `(y : Int)` iff `PartrecEval c (fun _ => x) y`.
    - It diverges on `(x : Int)` iff `c` is undefined at `x`. -/
theorem promo_turing_complete_nat (c : PartrecCode 1) (x : Nat) :
    (∀ y : Nat, HaltsWith (compileToPromoNat c) (x : Int) (y : Int) ↔
      PartrecEval c (fun _ => x) y) ∧
    (Diverges (compileToPromoNat c) (x : Int) ↔
      ¬ ∃ y : Nat, PartrecEval c (fun _ => x) y) := by
  have hwf := compileUnary_wf c
  constructor
  · intro y
    constructor
    · intro hh
      by_cases hconv : ∃ y' : Nat, PartrecEval c (fun _ => x) y'
      · rcases hconv with ⟨y', hy'⟩
        have hh' := translate_halts hwf (compileUnary_halts c x y' hy')
        have heq : (y : Int) = (y' : Int) := haltsWith_unique hh hh'
        have hy_eq : y = y' := by omega
        subst hy_eq
        exact hy'
      · exfalso
        exact not_halts_and_diverges hh (translate_diverges hwf (compileUnary_diverges c x hconv))
    · intro heval
      exact translate_halts hwf (compileUnary_halts c x y heval)
  · constructor
    · intro hd hconv
      rcases hconv with ⟨y, hy⟩
      exact not_halts_and_diverges (translate_halts hwf (compileUnary_halts c x y hy)) hd
    · intro hnd
      exact translate_diverges hwf (compileUnary_diverges c x hnd)

/-- **Turing Completeness of Promo v1 (on native signed `ℤ`)**:
    For every unary partial computable function on `ℤ` (represented via the canonical
    `ℤ ≃ ℕ` bijection `encodeInt`/`decodeInt` by any `c : PartrecCode 1`), the explicit
    six-symbol xPromo word `compileToPromoInt c` computes it natively on signed integer inputs:
    - It halts on `x : Int` with `y : Int` iff `PartrecEval c (fun _ => encodeInt x) (encodeInt y)`.
    - It diverges on `x : Int` iff `c` is undefined at `encodeInt x`. -/
theorem promo_turing_complete_int (c : PartrecCode 1) (x : Int) :
    (∀ y : Int, HaltsWith (compileToPromoInt c) x y ↔
      PartrecEval c (fun _ => encodeInt x) (encodeInt y)) ∧
    (Diverges (compileToPromoInt c) x ↔
      ¬ ∃ y : Nat, PartrecEval c (fun _ => encodeInt x) y) := by
  have hwf := compileUnary_wf c
  have hnn := compileUnary_nonneg c
  constructor
  · intro y
    rw [compileToPromoInt, translateSigned_halts_iff hwf hnn x y]
    rw [← translate_halts_iff hwf]
    exact (promo_turing_complete_nat c (encodeInt x)).1 (encodeInt y)
  · rw [compileToPromoInt, translateSigned_diverges_iff hwf hnn x]
    rw [← translate_diverges_iff hwf]
    exact (promo_turing_complete_nat c (encodeInt x)).2

end Promo.Partrec

