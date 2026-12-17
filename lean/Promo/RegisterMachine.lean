import Promo.Shortcuts

namespace Promo.RM

/-!
# Shepherdson-Sturgis Register Machines and Promo v1 Translation

This module formalizes the register-machine translation from `UNIVERSALITY.md`
and `register_translation.py`:

1. Register-machine syntax (`RMInstr`, `RMProg`) and small-step semantics
   (`rmStep`, `RMStepN`, `RMSteps`, `RMHaltsWith`, `RMDiverges`).
2. Exact 6-symbol Promo v1 compiler `translate : RMProg → String` with full
   decoder correctness (`decode_translate`) and exact simulation
   (`translate_halts_iff`, `translate_diverges_iff`).
3. Canonical `Int ↔ Nat` bijection (`encodeInt`, `decodeInt`) and the signed
   input/output adapters (`wrapSigned`, `translateSigned`) proving native
   signed integer universality.
-/

/-! ## 1. Register Machine Syntax and Semantics -/

/-- Register-machine instructions with 1-indexed registers (`r ≥ 1`) and
    explicit successors (`none` denotes halt `H`, `some j` denotes label `j`). -/
inductive RMInstr where
  | inc (r : Nat) (next : Option Nat)
  | dec (r : Nat) (next : Option Nat)
  | jump (next : Option Nat)
  | jnz (r : Nat) (yes no : Option Nat)
  deriving DecidableEq, Repr

/-- Register file mapping register index `r : Nat` to an integer value. -/
abbrev Regs := Nat → Int

namespace Regs

def zero : Regs := fun _ => 0

def init (inp : Int) : Regs := fun r => if r = 1 then inp else 0

def set (regs : Regs) (r : Nat) (v : Int) : Regs :=
  fun k => if k = r then v else regs k

@[simp] theorem set_self (regs : Regs) (r : Nat) (v : Int) : regs.set r v r = v := by
  simp [set]

@[simp] theorem set_other (regs : Regs) {r k : Nat} (h : k ≠ r) (v : Int) :
    regs.set r v k = regs k := by
  simp [set, h]

theorem set_set_self (regs : Regs) (r : Nat) (v1 v2 : Int) :
    (regs.set r v1).set r v2 = regs.set r v2 := by
  funext k
  by_cases h : k = r <;> simp [set, h]

theorem set_eq_self (regs : Regs) (r : Nat) : regs.set r (regs r) = regs := by
  funext k
  by_cases h : k = r <;> simp [set, h]

end Regs

/-- A finite register-machine program with instructions indexed `0 .. instrs.length - 1`
    and an entry label (`none` halts immediately). -/
structure RMProg where
  instrs : List RMInstr
  entry : Option Nat
  deriving DecidableEq, Repr

/-- Well-formedness: all register indices are `≥ 1` and all jump targets are in range. -/
def RMInstr.wf (m : Nat) : RMInstr → Prop
  | .inc r next => 1 ≤ r ∧ (∀ j, next = some j → j < m)
  | .dec r next => 1 ≤ r ∧ (∀ j, next = some j → j < m)
  | .jump next => ∀ j, next = some j → j < m
  | .jnz r yes no => 1 ≤ r ∧ (∀ j, yes = some j → j < m) ∧ (∀ j, no = some j → j < m)

def RMProg.wf (P : RMProg) : Prop :=
  (∀ j, P.entry = some j → j < P.instrs.length) ∧
  (∀ (i : Nat) (ins : RMInstr), P.instrs[i]? = some ins → RMInstr.wf P.instrs.length ins)

/-- Register machine configuration: current label (`none` = halted) and register values. -/
structure RMConfig where
  pc : Option Nat
  regs : Regs

/-- Single-step transition of a register machine. -/
def rmStep (P : RMProg) (c : RMConfig) : Option RMConfig :=
  match c.pc with
  | none => none
  | some i =>
    match P.instrs[i]? with
    | none => none
    | some (.inc r next) => some ⟨next, c.regs.set r (c.regs r + 1)⟩
    | some (.dec r next) => some ⟨next, c.regs.set r (c.regs r - 1)⟩
    | some (.jump next) => some ⟨next, c.regs⟩
    | some (.jnz r yes no) =>
      some ⟨if c.regs r ≠ 0 then yes else no, c.regs⟩

/-- Exact `n`-step register-machine execution. -/
inductive RMStepN (P : RMProg) : Nat → RMConfig → RMConfig → Prop where
  | refl (c : RMConfig) : RMStepN P 0 c c
  | tail {n : Nat} {c1 c2 c3 : RMConfig} :
      rmStep P c1 = some c2 → RMStepN P n c2 c3 → RMStepN P (n + 1) c1 c3

def RMSteps (P : RMProg) (c1 c2 : RMConfig) : Prop :=
  ∃ n, RMStepN P n c1 c2

namespace RMStepN

theorem single {P : RMProg} {c1 c2 : RMConfig} (h : rmStep P c1 = some c2) :
    RMStepN P 1 c1 c2 :=
  .tail h (.refl c2)

theorem trans {P : RMProg} {n m : Nat} {c1 c2 c3 : RMConfig}
    (h1 : RMStepN P n c1 c2) (h2 : RMStepN P m c2 c3) :
    RMStepN P (n + m) c1 c3 := by
  induction h1 with
  | refl _ => simpa [Nat.zero_add] using h2
  | tail hs _ ih =>
    have := RMStepN.tail hs (ih h2)
    simpa [Nat.add_right_comm, Nat.add_assoc] using this

theorem deterministic {P : RMProg} {n : Nat} {c c1 c2 : RMConfig}
    (h1 : RMStepN P n c c1) (h2 : RMStepN P n c c2) : c1 = c2 := by
  induction h1 generalizing c2 with
  | refl _ => cases h2; rfl
  | tail hs1 _ ih =>
    cases h2 with
    | tail hs2 h2' =>
      rw [hs1] at hs2
      injection hs2 with eq
      subst eq
      exact ih h2'

theorem wf_preserve {P : RMProg} (hwf : P.wf) {n : Nat} {c1 c2 : RMConfig}
    (hrun : RMStepN P n c1 c2) (hpc : ∀ j, c1.pc = some j → j < P.instrs.length) :
    ∀ j, c2.pc = some j → j < P.instrs.length := by
  induction hrun with
  | refl _ => exact hpc
  | @tail m ca cb cc hs _ ih =>
    apply ih
    intro j hj
    cases hpc1 : ca.pc with
    | none => simp [rmStep, hpc1] at hs
    | some i =>
      have hi : i < P.instrs.length := hpc i hpc1
      cases hget : P.instrs[i]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hget
        omega
      | some ins =>
        have hins := hwf.2 i ins hget
        simp [rmStep, hpc1, hget] at hs
        cases ins with
        | inc r next =>
          simp at hs
          rcases hs with ⟨rfl, _⟩
          exact hins.2 j hj
        | dec r next =>
          simp at hs
          rcases hs with ⟨rfl, _⟩
          exact hins.2 j hj
        | jump next =>
          simp at hs
          rcases hs with ⟨rfl, _⟩
          exact hins j hj
        | jnz r yes no =>
          simp only [Option.some.injEq] at hs
          subst hs
          dsimp only at hj
          split at hj
          · exact hins.2.2 j hj
          · exact hins.2.1 j hj

end RMStepN

namespace RMSteps

theorem refl (P : RMProg) (c : RMConfig) : RMSteps P c c := ⟨0, .refl c⟩

theorem single {P : RMProg} {c1 c2 : RMConfig} (h : rmStep P c1 = some c2) :
    RMSteps P c1 c2 := ⟨1, .single h⟩

theorem trans {P : RMProg} {c1 c2 c3 : RMConfig}
    (h1 : RMSteps P c1 c2) (h2 : RMSteps P c2 c3) : RMSteps P c1 c3 := by
  rcases h1 with ⟨n, hn⟩
  rcases h2 with ⟨m, hm⟩
  exact ⟨n + m, hn.trans hm⟩

end RMSteps

/-- Initial register-machine configuration on integer input `inp` in `R₁`. -/
def rmInit (P : RMProg) (inp : Int) : RMConfig :=
  ⟨P.entry, Regs.init inp⟩

/-- A register machine halts on `inp` with output `out` in `R₁`. -/
def RMHaltsWith (P : RMProg) (inp out : Int) : Prop :=
  ∃ regs : Regs, RMSteps P (rmInit P inp) ⟨none, regs⟩ ∧ regs 1 = out

/-- A register machine diverges on `inp`: it takes arbitrarily many steps. -/
def RMDiverges (P : RMProg) (inp : Int) : Prop :=
  ∀ n : Nat, ∃ c : RMConfig, RMStepN P n (rmInit P inp) c

/-- For any well-formed program, every configuration either halts or steps. -/
theorem rmStep_of_wf {P : RMProg} (c : RMConfig)
    (hpc : ∀ j, c.pc = some j → j < P.instrs.length) :
    c.pc = none ∨ ∃ c', rmStep P c = some c' := by
  cases h : c.pc with
  | none => exact Or.inl rfl
  | some i =>
    right
    have hi : i < P.instrs.length := hpc i h
    cases hget : P.instrs[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hget
      omega
    | some ins =>
      cases ins <;> simp [rmStep, h, hget]

theorem rm_halts_or_diverges {P : RMProg} (hwf : P.wf) (inp : Int) :
    (∃ out, RMHaltsWith P inp out) ∨ RMDiverges P inp := by
  by_cases hh : ∃ n regs, RMStepN P n (rmInit P inp) ⟨none, regs⟩
  · left
    rcases hh with ⟨n, regs, hrun⟩
    exact ⟨regs 1, regs, ⟨n, hrun⟩, rfl⟩
  · right
    intro n
    induction n with
    | zero => exact ⟨rmInit P inp, .refl _⟩
    | succ k ih =>
      rcases ih with ⟨c, hc⟩
      have hpc := RMStepN.wf_preserve hwf hc hwf.1
      rcases rmStep_of_wf c hpc with hnone | ⟨c', hstep⟩
      · exfalso
        cases c with
        | mk pc regs =>
          simp at hnone
          subst hnone
          exact hh ⟨k, regs, hc⟩
      · exact ⟨c', hc.trans (.single hstep)⟩

/-! ## 2. Exact Six-Symbol Promo v1 Translation -/

/-- Procedure number assigned to label `pc`: `none ↦ 0`, `some i ↦ 2 + i`. -/
def procNum : Option Nat → Nat
  | none => 0
  | some i => 2 + i

/-- Signed unary symbol run `U(d)`: `+^d` if `d ≥ 0`, `-^|d|` if `d < 0`. -/
def emitUnary (d : Int) : List Symbol :=
  if 0 ≤ d then List.replicate d.toNat .plus
  else List.replicate (-d).toNat .minus

/-- Corresponding decoded instruction list for `emitUnary d`. -/
def instrsUnary (d : Int) : Body :=
  if 0 ≤ d then List.replicate d.toNat (.add 1)
  else List.replicate (-d).toNat (.add (-1))

/-- Binary encoding `B(k)` of a positive procedure number `k ≥ 1` (`1 → #`, `0 → @`). -/
def emitBinGo : Nat → Nat → List Symbol → List Symbol
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    if k ≤ 1 then .hash :: acc
    else
      let bit := if k % 2 = 1 then Symbol.hash else Symbol.atSign
      emitBinGo fuel (k / 2) (bit :: acc)

def emitBin (k : Nat) : List Symbol :=
  emitBinGo k k []

/-- `Set(i, j)` symbol sequence: `<` `U(p(j) - p(i))` `>`. -/
def emitSet (i : Nat) (dest : Option Nat) : List Symbol :=
  .left :: emitUnary ((procNum dest : Int) - (2 + i : Int)) ++ [.right]

def instrsSet (i : Nat) (dest : Option Nat) : Body :=
  .move (-1) :: instrsUnary ((procNum dest : Int) - (2 + i : Int)) ++ [.move 1]

/-- Procedure 0 (main): `><` `<+<` `U(p(entry))` `#>>`. -/
def emitMain (entry : Option Nat) : List Symbol :=
  [.right, .left, .left, .plus, .left] ++ emitUnary (procNum entry : Int) ++ [.hash, .right, .right]

def instrsMain (entry : Option Nat) : Body :=
  [.move 1, .move (-1), .move (-1), .add 1, .move (-1)] ++
    instrsUnary (procNum entry : Int) ++ [.staticCall 1, .move 1, .move 1]

/-- Procedure 1 (dispatcher): `@#`. -/
def emitDispatcher : List Symbol := [.atSign, .hash]

def instrsDispatcher : Body := [.dynCall 1, .staticCall 1]

/-- Procedure `2 + i` for instruction `ins` at label `i` (with `m = P.instrs.length`). -/
def emitInstrBody (m i : Nat) : RMInstr → List Symbol
  | .inc r dest =>
    List.replicate r .right ++ (.plus :: List.replicate r .left) ++ emitSet i dest
  | .dec r dest =>
    List.replicate r .right ++ (.minus :: List.replicate r .left) ++ emitSet i dest
  | .jump dest =>
    emitSet i dest
  | .jnz r _ no =>
    emitSet i no ++ List.replicate r .right ++ emitBin (2 + m + i) ++ List.replicate r .left

def instrsInstrBody (m i : Nat) : RMInstr → Body
  | .inc r dest =>
    List.replicate r (.move 1) ++ (.add 1 :: List.replicate r (.move (-1))) ++ instrsSet i dest
  | .dec r dest =>
    List.replicate r (.move 1) ++ (.add (-1) :: List.replicate r (.move (-1))) ++ instrsSet i dest
  | .jump dest =>
    instrsSet i dest
  | .jnz r _ no =>
    instrsSet i no ++ List.replicate r (.move 1) ++ [.staticCall (2 + m + i)] ++
      List.replicate r (.move (-1))

/-- Helper procedure `2 + m + i` for instruction `ins` at label `i`. -/
def emitHelperBody : RMInstr → List Symbol
  | .jnz r yes no =>
    List.replicate (r + 1) .left ++
      emitUnary ((procNum yes : Int) - (procNum no : Int)) ++
      List.replicate (r + 1) .right
  | _ => []

def instrsHelperBody : RMInstr → Body
  | .jnz r yes no =>
    List.replicate (r + 1) (.move (-1)) ++
      instrsUnary ((procNum yes : Int) - (procNum no : Int)) ++
      List.replicate (r + 1) (.move 1)
  | _ => []

/-- Join a non-empty list of symbol bodies with `+-` separators. -/
def joinBodies : List (List Symbol) → List Symbol
  | [] => []
  | [b] => b
  | b :: rest => b ++ .plus :: .minus :: joinBodies rest

/-- All symbol bodies of `translate P` in procedure-number order:
    `[main, dispatcher] ++ instrBodies ++ helperBodies`. -/
def translateBodies (P : RMProg) : List (List Symbol) :=
  let m := P.instrs.length
  let instrBodies := P.instrs.mapIdx (fun i ins => emitInstrBody m i ins)
  let helperBodies := P.instrs.map emitHelperBody
  [emitMain P.entry, emitDispatcher] ++ instrBodies ++ helperBodies

/-- All decoded instruction bodies of `translate P`. -/
def translateProcs (P : RMProg) : List Body :=
  let m := P.instrs.length
  let instrProcs := P.instrs.mapIdx (fun i ins => instrsInstrBody m i ins)
  let helperProcs := P.instrs.map instrsHelperBody
  [instrsMain P.entry, instrsDispatcher] ++ instrProcs ++ helperProcs

/-- Compile a register-machine program into a six-symbol xPromo word. -/
def translate (P : RMProg) : String :=
  renderSymbols (joinBodies (translateBodies P))

/-! ## 3. Decoder Correctness for `translate P` -/

/-- A symbol list is separator-free (`SepFree`) if it contains no adjacent `+-`
    and does not end with `+` (so joining with `+-` never creates unintended splits). -/
def SepFree : List Symbol → Prop
  | [] => True
  | [.plus] => False
  | .plus :: .minus :: _ => False
  | _ :: rest => SepFree rest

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

private theorem splitBodies_sepFree_append (b tail : List Symbol)
    (hsf : SepFree b)
    (hd : List Symbol) (bs : List (List Symbol)) (htail : splitBodies tail = hd :: bs) :
    splitBodies (b ++ tail) = (b ++ hd) :: bs := by
  induction b with
  | nil => simpa using htail
  | cons s rest ih =>
    cases s with
    | plus =>
      cases rest with
      | nil => cases hsf
      | cons s2 rest2 =>
        cases s2 with
        | minus => cases hsf
        | plus | left | right | hash | atSign =>
          have ih' := ih hsf
          simp only [List.cons_append]
          apply splitBodies_cons_plus
          · intro r hr; cases hr
          · exact ih'
    | minus | left | right | hash | atSign =>
      simp only [List.cons_append]
      exact splitBodies_cons_nonplus _ (by decide) _ _ _ (ih hsf)

private theorem splitBodies_sepFree_alone (b : List Symbol) (hsf : SepFree b) :
    splitBodies b = [b] := by
  have h := splitBodies_sepFree_append b [] hsf [] [] rfl
  simpa using h

theorem splitBodies_joinBodies (bs : List (List Symbol))
    (hnonempty : bs ≠ []) (hsf : ∀ b ∈ bs, SepFree b) :
    splitBodies (joinBodies bs) = bs := by
  induction bs with
  | nil => exact absurd rfl hnonempty
  | cons b rest ih =>
    cases rest with
    | nil =>
      exact splitBodies_sepFree_alone b (hsf b (List.mem_cons_self ..))
    | cons b2 rest2 =>
      have hrest := ih (List.cons_ne_nil b2 rest2) (fun x hx => hsf x (List.mem_cons_of_mem b hx))
      simp only [joinBodies]
      have hsep : splitBodies (.plus :: .minus :: joinBodies (b2 :: rest2)) =
          [] :: (b2 :: rest2) := by
        change [] :: splitBodies (joinBodies (b2 :: rest2)) = _
        rw [hrest]
      have h := splitBodies_sepFree_append b (.plus :: .minus :: joinBodies (b2 :: rest2))
        (hsf b (List.mem_cons_self ..)) [] (b2 :: rest2) hsep
      simpa using h

private theorem sepFree_append_of_nonplus (a b : List Symbol)
    (ha : SepFree a) (hb : SepFree b) : SepFree (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons s rest ih =>
    cases s with
    | plus =>
      cases rest with
      | nil => cases ha
      | cons s2 rest2 =>
        cases s2 with
        | minus => cases ha
        | plus | left | right | hash | atSign =>
          exact ih ha
    | minus | left | right | hash | atSign =>
      exact ih ha

private theorem sepFree_replicate_nonplus (s : Symbol) (hs : s ≠ .plus) (k : Nat) :
    SepFree (List.replicate k s) := by
  induction k with
  | zero => trivial
  | succ j ih =>
    cases s with
    | plus => exact absurd rfl hs
    | minus | left | right | hash | atSign =>
      simpa [List.replicate_succ, SepFree] using ih

private theorem sepFree_replicate_plus_cons (k : Nat) (s : Symbol) (hs1 : s ≠ .minus)
    (rest : List Symbol) (hrest : SepFree (s :: rest)) :
    SepFree (List.replicate k .plus ++ s :: rest) := by
  induction k with
  | zero => exact hrest
  | succ j ih =>
    cases j with
    | zero =>
      cases s with
      | minus => exact absurd rfl hs1
      | plus | left | right | hash | atSign =>
        simpa [SepFree] using hrest
    | succ m =>
      simpa [List.replicate_succ, List.cons_append, SepFree] using ih

private theorem sepFree_unary_cons (d : Int) (s : Symbol) (hs1 : s ≠ .minus)
    (rest : List Symbol) (hrest : SepFree (s :: rest)) :
    SepFree (emitUnary d ++ s :: rest) := by
  unfold emitUnary
  split
  · exact sepFree_replicate_plus_cons d.toNat s hs1 rest hrest
  · exact sepFree_append_of_nonplus _ _ (sepFree_replicate_nonplus .minus (by decide) _) hrest

private theorem sepFree_emitBinGo (fuel k : Nat) (acc : List Symbol)
    (hacc : SepFree acc) : SepFree (emitBinGo fuel k acc) := by
  induction fuel generalizing k acc with
  | zero => exact hacc
  | succ f ih =>
    unfold emitBinGo
    split
    · exact hacc
    · apply ih
      split <;> exact hacc

private theorem sepFree_emitBin (k : Nat) : SepFree (emitBin k) :=
  sepFree_emitBinGo k k [] trivial

private theorem sepFree_emitSet (i : Nat) (dest : Option Nat) :
    SepFree (emitSet i dest) := by
  unfold emitSet
  exact sepFree_unary_cons _ .right (by decide) [] trivial

private theorem sepFree_emitMain (entry : Option Nat) : SepFree (emitMain entry) := by
  unfold emitMain
  simp only [List.cons_append, List.nil_append, SepFree]
  exact sepFree_unary_cons _ .hash (by decide) [.right, .right] trivial

private theorem sepFree_emitDispatcher : SepFree emitDispatcher := trivial

private theorem sepFree_emitInstrBody (m i : Nat) (ins : RMInstr) (hwf : ins.wf m) :
    SepFree (emitInstrBody m i ins) := by
  cases ins with
  | inc r dest =>
    have hr : 1 ≤ r := hwf.1
    cases r with
    | zero => omega
    | succ r' =>
      dsimp only [emitInstrBody]
      rw [List.append_assoc]
      apply sepFree_append_of_nonplus
      · exact sepFree_replicate_nonplus .right (by decide) _
      · apply sepFree_append_of_nonplus
        · change SepFree (.plus :: .left :: List.replicate r' .left)
          simp only [SepFree]
          exact sepFree_replicate_nonplus .left (by decide) r'
        · exact sepFree_emitSet i dest
  | dec r dest =>
    dsimp only [emitInstrBody]
    rw [List.append_assoc]
    apply sepFree_append_of_nonplus
    · exact sepFree_replicate_nonplus .right (by decide) _
    · apply sepFree_append_of_nonplus
      · change SepFree (.minus :: List.replicate r .left)
        exact sepFree_replicate_nonplus .left (by decide) r
      · exact sepFree_emitSet i dest
  | jump dest =>
    exact sepFree_emitSet i dest
  | jnz r _ no =>
    dsimp only [emitInstrBody]
    apply sepFree_append_of_nonplus
    · apply sepFree_append_of_nonplus
      · apply sepFree_append_of_nonplus
        · exact sepFree_emitSet i no
        · exact sepFree_replicate_nonplus .right (by decide) r
      · exact sepFree_emitBin (2 + m + i)
    · exact sepFree_replicate_nonplus .left (by decide) r

private theorem sepFree_emitHelperBody (ins : RMInstr) : SepFree (emitHelperBody ins) := by
  cases ins with
  | jnz r yes no =>
    dsimp only [emitHelperBody]
    rw [List.append_assoc]
    apply sepFree_append_of_nonplus
    · exact sepFree_replicate_nonplus .left (by decide) (r + 1)
    · rw [List.replicate_succ]
      exact sepFree_unary_cons _ .right (by decide) (List.replicate r .right)
        (sepFree_replicate_nonplus .right (by decide) (r + 1))
  | inc _ _ | dec _ _ | jump _ => trivial

/-! ### Body parsing lemmas (`parseBody`) -/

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

private theorem parseBody_replicate_right (k : Nat) (tail : List Symbol) :
    parseBody (List.replicate k .right ++ tail) = List.replicate k (.move 1) ++ parseBody tail := by
  induction k with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

private theorem parseBody_replicate_left (k : Nat) (tail : List Symbol) :
    parseBody (List.replicate k .left ++ tail) = List.replicate k (.move (-1)) ++ parseBody tail := by
  induction k with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

private theorem parseBody_unary (d : Int) (tail : List Symbol) :
    parseBody (emitUnary d ++ tail) = instrsUnary d ++ parseBody tail := by
  unfold emitUnary instrsUnary
  split
  · exact parseBody_replicate_plus _ tail
  · exact parseBody_replicate_minus _ tail

/-- Helper: parsing a binary `#`/`@` sequence into `staticCall`. -/
private def bitsValue (acc : Nat) : List Symbol → Nat
  | .hash :: rest => bitsValue (2 * acc + 1) rest
  | .atSign :: rest => bitsValue (2 * acc) rest
  | _ => acc

private theorem parseBody_hash_bits (bits tail : List Symbol)
    (hbits : ∀ s ∈ bits, s = .hash ∨ s = .atSign)
    (htail : ∀ s r, tail = s :: r → s ≠ .hash ∧ s ≠ .atSign)
    (acc : Nat) :
    parseBodyGo (.inHash acc) (bits ++ tail) =
      .staticCall (bitsValue acc bits) :: parseBody tail := by
  induction bits generalizing acc with
  | nil =>
    cases tail with
    | nil => rfl
    | cons s r =>
      have ⟨h1, h2⟩ := htail s r rfl
      cases s with
      | hash => exact absurd rfl h1
      | atSign => exact absurd rfl h2
      | plus => rfl
      | minus => rfl
      | left => rfl
      | right => rfl
  | cons b rest ih =>
    have hb := hbits b (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s = .hash ∨ s = .atSign :=
      fun s hs => hbits s (List.mem_cons_of_mem b hs)
    rcases hb with rfl | rfl
    · exact ih hrest (2 * acc + 1)
    · exact ih hrest (2 * acc)

private theorem emitBinGo_spec (fuel k : Nat) (hk : 1 ≤ k) (hfuel : k ≤ fuel)
    (bits : List Symbol) (hbits : ∀ s ∈ bits, s = .hash ∨ s = .atSign) :
    ∃ rest, emitBinGo fuel k bits = .hash :: rest ∧
      (∀ s ∈ rest, s = .hash ∨ s = .atSign) ∧
      bitsValue 1 rest = bitsValue k bits := by
  induction fuel generalizing k bits with
  | zero => omega
  | succ f ih =>
    unfold emitBinGo
    by_cases hle : k ≤ 1
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [hle, ↓reduceIte]
      exact ⟨bits, rfl, hbits, rfl⟩
    · simp only [hle, ↓reduceIte]
      have hdiv_pos : 1 ≤ k / 2 := by omega
      have hdiv_le : k / 2 ≤ f := by omega
      let bit := if k % 2 = 1 then Symbol.hash else Symbol.atSign
      have hbits' : ∀ s ∈ bit :: bits, s = .hash ∨ s = .atSign := by
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · dsimp only [bit]; split <;> simp
        · exact hbits s hs
      rcases ih (k / 2) hdiv_pos hdiv_le (bit :: bits) hbits' with ⟨rest, heq, hrest, hval⟩
      refine ⟨rest, heq, hrest, ?_⟩
      rw [hval]
      dsimp only [bit]
      by_cases hmod : k % 2 = 1
      · simp only [hmod, ↓reduceIte, bitsValue]
        have h2 : 2 * (k / 2) + 1 = k := by omega
        rw [h2]
      · simp only [hmod, ↓reduceIte, bitsValue]
        have h2 : 2 * (k / 2) = k := by omega
        rw [h2]

private theorem parseBody_emitBin (k : Nat) (hk : 1 ≤ k) (tail : List Symbol)
    (htail : ∀ s r, tail = s :: r → s ≠ .hash ∧ s ≠ .atSign) :
    parseBody (emitBin k ++ tail) = .staticCall k :: parseBody tail := by
  unfold emitBin
  rcases emitBinGo_spec k k hk (Nat.le_refl k) [] (by intro s hs; cases hs) with
    ⟨rest, heq, hrest, hval⟩
  rw [heq, List.cons_append]
  change parseBodyGo (.inHash 1) (rest ++ tail) = _
  rw [parseBody_hash_bits rest tail hrest htail 1, hval]
  rfl

private theorem parseBody_emitSet (i : Nat) (dest : Option Nat) (tail : List Symbol) :
    parseBody (emitSet i dest ++ tail) = instrsSet i dest ++ parseBody tail := by
  unfold emitSet instrsSet
  simp only [List.cons_append, List.append_assoc, List.nil_append, parseBody_left]
  rw [parseBody_unary]
  simp only [parseBody_right]

private theorem parseBody_emitMain (entry : Option Nat) :
    parseBody (emitMain entry) = instrsMain entry := by
  unfold emitMain instrsMain
  simp only [List.cons_append, List.nil_append,
    parseBody_right, parseBody_left, parseBody_plus]
  rw [parseBody_unary]
  rfl

private theorem parseBody_emitDispatcher :
    parseBody emitDispatcher = instrsDispatcher := rfl

private theorem parseBody_emitInstrBody (m i : Nat) (ins : RMInstr) (hwf : ins.wf m) :
    parseBody (emitInstrBody m i ins) = instrsInstrBody m i ins := by
  cases ins with
  | inc r dest =>
    unfold emitInstrBody instrsInstrBody
    simp only [List.append_assoc, List.cons_append]
    rw [parseBody_replicate_right, parseBody_plus, parseBody_replicate_left]
    have hs := parseBody_emitSet i dest []
    simpa using hs
  | dec r dest =>
    unfold emitInstrBody instrsInstrBody
    simp only [List.append_assoc, List.cons_append]
    rw [parseBody_replicate_right, parseBody_minus, parseBody_replicate_left]
    have hs := parseBody_emitSet i dest []
    simpa using hs
  | jump dest =>
    have hs := parseBody_emitSet i dest []
    simpa [emitInstrBody, instrsInstrBody] using hs
  | jnz r _ no =>
    unfold emitInstrBody instrsInstrBody
    have hr : 1 ≤ r := hwf.1
    cases r with
    | zero => omega
    | succ r' =>
      simp only [List.append_assoc]
      rw [parseBody_emitSet, parseBody_replicate_right]
      have hbin := parseBody_emitBin (2 + m + i) (by omega)
        (List.replicate (r' + 1) .left) (by
          intro s tl htl
          simp only [List.replicate_succ] at htl
          injection htl with hs _
          subst hs
          exact ⟨by decide, by decide⟩)
      have hleft := parseBody_replicate_left (r' + 1) []
      simp only [List.append_nil, parseBody_nil] at hleft
      rw [hbin, hleft]
      simp

private theorem parseBody_emitHelperBody (ins : RMInstr) :
    parseBody (emitHelperBody ins) = instrsHelperBody ins := by
  cases ins with
  | jnz r yes no =>
    unfold emitHelperBody instrsHelperBody
    simp only [List.append_assoc]
    have hright := parseBody_replicate_right (r + 1) []
    simp only [List.append_nil, parseBody_nil] at hright
    rw [parseBody_replicate_left, parseBody_unary, hright]
  | inc _ _ | dec _ _ | jump _ => rfl

/-- Master decoder correctness theorem: `decode (translate P)` produces exact xPromo mode
    and the exact procedure list `translateProcs P`. -/
theorem decode_translate (P : RMProg) (hwf : P.wf) :
    decode (translate P) = ⟨true, translateProcs P⟩ := by
  unfold decode translate decodeSymbols
  rw [filterSymbols_renderSymbols]
  have hsf : ∀ b ∈ translateBodies P, SepFree b := by
    intro b hb
    simp only [translateBodies, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((rfl | rfl) | hmem) | hmem
    · exact sepFree_emitMain P.entry
    · exact sepFree_emitDispatcher
    · rw [List.mem_iff_getElem?] at hmem
      rcases hmem with ⟨idx, hidx⟩
      rw [List.getElem?_mapIdx] at hidx
      cases hget : P.instrs[idx]? with
      | none => rw [hget] at hidx; cases hidx
      | some ins =>
        rw [hget] at hidx
        injection hidx with eq
        subst eq
        exact sepFree_emitInstrBody P.instrs.length idx ins (hwf.2 idx ins hget)
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨ins, _, rfl⟩
      exact sepFree_emitHelperBody ins
  have hne : translateBodies P ≠ [] := by simp [translateBodies]
  have hsplit := splitBodies_joinBodies (translateBodies P) hne hsf
  have hx : isXMode (joinBodies (translateBodies P)) = true := by
    unfold translateBodies
    simp [joinBodies, emitMain, isXMode]
  rw [hx, hsplit]
  congr 1
  unfold translateBodies translateProcs
  simp only [List.map_append, List.map_cons, List.map_nil, parseBody_emitMain,
    parseBody_emitDispatcher]
  congr 1
  · congr 1
    apply List.ext_getElem?
    intro idx
    simp only [List.getElem?_map, List.getElem?_mapIdx]
    cases hget : P.instrs[idx]? with
    | none => rfl
    | some ins =>
      simp only [Option.map_some]
      exact congrArg some (parseBody_emitInstrBody P.instrs.length idx ins (hwf.2 idx ins hget))
  · rw [List.map_map]
    apply List.map_congr_left
    intro ins _
    exact parseBody_emitHelperBody ins

/-! ## 4. Small-Step Simulation of Register Machines by Promo v1 -/

/-- Simulation invariant: Promo tape matches register-machine state `(pc, regs)`.
    - Cell `-2` holds `procNum pc` (`0` for halt, `2 + i` for label `i`).
    - Cell `-1` holds the constant guard `1`.
    - Cell `r - 1` holds `regs r` for every `r ≥ 1`. -/
def TapeMatches (t : Tape) (pc : Option Nat) (regs : Regs) : Prop :=
  t (-2) = (procNum pc : Int) ∧
  t (-1) = 1 ∧
  ∀ r : Nat, 1 ≤ r → t ((r : Int) - 1) = regs r

private theorem getProc?_translateProcs_0 (P : RMProg) :
    getProc? (translateProcs P) 0 = some (instrsMain P.entry) := rfl

private theorem getProc?_translateProcs_1 (P : RMProg) :
    getProc? (translateProcs P) 1 = some instrsDispatcher := rfl

private theorem getProc?_translateProcs_instr (P : RMProg) {i : Nat} {ins : RMInstr}
    (hget : P.instrs[i]? = some ins) :
    getProc? (translateProcs P) (2 + i) = some (instrsInstrBody P.instrs.length i ins) := by
  have hi : i < P.instrs.length := by
    by_cases h : i < P.instrs.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
      cases hget
  unfold getProc? translateProcs
  simp only [List.cons_append, List.nil_append]
  have heq : 2 + i = i + 1 + 1 := by omega
  rw [heq]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [hi])]
  rw [List.getElem?_mapIdx, hget]
  rfl

private theorem getProc?_translateProcs_helper (P : RMProg) {i : Nat} {ins : RMInstr}
    (hget : P.instrs[i]? = some ins) :
    getProc? (translateProcs P) (2 + P.instrs.length + i) = some (instrsHelperBody ins) := by
  unfold getProc? translateProcs
  simp only [List.cons_append, List.nil_append]
  have heq : 2 + P.instrs.length + i = (P.instrs.length + i) + 1 + 1 := by omega
  rw [heq]
  simp only [List.getElem?_cons_succ]
  have hlen : (P.instrs.mapIdx (fun i ins => instrsInstrBody P.instrs.length i ins)).length =
      P.instrs.length := List.length_mapIdx ..
  rw [List.getElem?_append_right (by omega)]
  rw [hlen, Nat.add_sub_cancel_left, List.getElem?_map, hget]
  rfl

private theorem exec_unary (procs : List Body) (d : Int) (t : Tape) (h : Int) (rest : List Instr) :
    Steps procs ⟨t, h, instrsUnary d ++ rest⟩ ⟨t.add h d, h, rest⟩ := by
  unfold instrsUnary
  split
  · rename_i hge
    have s := Steps.add_ones procs d.toNat t h rest
    have hd : (d.toNat : Int) = d := Int.toNat_of_nonneg hge
    rw [hd] at s
    exact s
  · rename_i hlt
    have s := Steps.sub_ones procs (-d).toNat t h rest
    have hd : -((-d).toNat : Int) = d := by omega
    rw [hd] at s
    exact s

private theorem exec_set (procs : List Body) (i : Nat) (dest : Option Nat)
    (t : Tape) (ht : t (-2) = (2 + i : Int)) (rest : List Instr) :
    Steps procs ⟨t, -1, instrsSet i dest ++ rest⟩
      ⟨t.set (-2) (procNum dest : Int), -1, rest⟩ := by
  unfold instrsSet
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  apply Steps.trans (Steps.move_step t (-1) (-1) _)
  have hpos : (-1 : Int) + (-1) = -2 := by omega
  rw [hpos]
  apply Steps.trans (exec_unary procs ((procNum dest : Int) - (2 + i : Int)) t (-2) (.move 1 :: rest))
  apply Steps.trans (Steps.move_step _ (-2) 1 rest)
  have hback : (-2 : Int) + 1 = -1 := by omega
  rw [hback]
  have htape : t.add (-2) ((procNum dest : Int) - (2 + i : Int)) =
      t.set (-2) (procNum dest : Int) := by
    rw [Tape.add_eq_set, ht]
    congr 1
    omega
  rw [htape]
  exact Steps.refl _ _

/-- Initialization: executing `instrsMain P.entry` from `initConfig` establishes `TapeMatches`
    at head `-2` with pending `[.staticCall 1, .move 1, .move 1]`. -/
theorem exec_init (P : RMProg) (inp : Int) :
    ∃ t0 : Tape,
      Steps (translateProcs P) ⟨Tape.init true inp, 0, instrsMain P.entry⟩
        ⟨t0, -2, [.staticCall 1, .move 1, .move 1]⟩ ∧
      TapeMatches t0 P.entry (Regs.init inp) := by
  unfold instrsMain
  simp only [List.cons_append, List.nil_append]
  -- `> < < + <`
  have s1 := Steps.move_step (procs := translateProcs P) (Tape.init true inp) 0 1
    (.move (-1) :: .move (-1) :: .add 1 :: .move (-1) ::
      (instrsUnary (procNum P.entry : Int) ++ [.staticCall 1, .move 1, .move 1]))
  have s2 := Steps.move_step (procs := translateProcs P) (Tape.init true inp) (0 + 1) (-1)
    (.move (-1) :: .add 1 :: .move (-1) ::
      (instrsUnary (procNum P.entry : Int) ++ [.staticCall 1, .move 1, .move 1]))
  have s3 := Steps.move_step (procs := translateProcs P) (Tape.init true inp) (0 + 1 + (-1)) (-1)
    (.add 1 :: .move (-1) ::
      (instrsUnary (procNum P.entry : Int) ++ [.staticCall 1, .move 1, .move 1]))
  have hneg1 : (0 : Int) + 1 + (-1) + (-1) = -1 := by omega
  rw [hneg1] at s3
  let t1 := (Tape.init true inp).add (-1) 1
  have s4 := Steps.add_step (procs := translateProcs P) (Tape.init true inp) (-1) 1
    (.move (-1) :: (instrsUnary (procNum P.entry : Int) ++ [.staticCall 1, .move 1, .move 1]))
  have s5 := Steps.move_step (procs := translateProcs P) t1 (-1) (-1)
    (instrsUnary (procNum P.entry : Int) ++ [.staticCall 1, .move 1, .move 1])
  have hneg2 : (-1 : Int) + (-1) = -2 := by omega
  rw [hneg2] at s5
  have s6 := exec_unary (translateProcs P) (procNum P.entry : Int) t1 (-2)
    [.staticCall 1, .move 1, .move 1]
  refine ⟨t1.add (-2) (procNum P.entry : Int),
    s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [t1, Tape.init]
  · simp [t1, Tape.init]
  · intro r hr
    have hne1 : ((r : Int) - 1) ≠ -2 := by omega
    have hne2 : ((r : Int) - 1) ≠ -1 := by omega
    simp only [t1, Tape.add_other _ hne1, Tape.add_other _ hne2, Tape.init, ↓reduceIte, Regs.init]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hne0 : ((r : Int) - 1) ≠ 0 := by omega
      simp [hr1, hne0]

/-- Executing one instruction body `2 + i` starting at head `-1` updates the tape to match
    the resulting `(pc', regs')` and returns to head `-1`. -/
private theorem exec_instrBody (P : RMProg) (hwf : P.wf) {i : Nat} {ins : RMInstr}
    (hget : P.instrs[i]? = some ins) {regs : Regs} {pc' : Option Nat} {regs' : Regs}
    (hstep : rmStep P ⟨some i, regs⟩ = some ⟨pc', regs'⟩)
    {t : Tape} (hm : TapeMatches t (some i) regs) (rest : List Instr) :
    ∃ t' : Tape,
      Steps (translateProcs P) ⟨t, -1, instrsInstrBody P.instrs.length i ins ++ rest⟩
        ⟨t', -1, rest⟩ ∧
      TapeMatches t' pc' regs' := by
  have hins := hwf.2 i ins hget
  rcases hm with ⟨ht2, ht1, hregs⟩
  simp only [procNum] at ht2
  cases ins with
  | inc r dest =>
    simp only [rmStep, hget, Option.some.injEq, RMConfig.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    have hr : 1 ≤ r := hins.1
    dsimp only [instrsInstrBody]
    simp only [List.append_assoc, List.cons_append]
    -- `>^r`
    have s1 := Steps.move_rights (translateProcs P) r t (-1)
      (.add 1 :: (List.replicate r (.move (-1)) ++ (instrsSet i dest ++ rest)))
    -- `+` at cell `-1 + r = r - 1`
    have haddr : (-1 : Int) + (r : Int) = (r : Int) - 1 := by omega
    rw [haddr] at s1
    have s2 := Steps.add_step (procs := translateProcs P) t ((r : Int) - 1) 1
      (List.replicate r (.move (-1)) ++ (instrsSet i dest ++ rest))
    let t1 := t.add ((r : Int) - 1) 1
    -- `<^r` back to `-1`
    have s3 := Steps.move_lefts (translateProcs P) r t1 ((r : Int) - 1) (instrsSet i dest ++ rest)
    have hback : (r : Int) - 1 - (r : Int) = -1 := by omega
    rw [hback] at s3
    -- `Set(i, dest)`
    have ht1_m2 : t1 (-2) = (2 + i : Int) := by
      have hne : (-2 : Int) ≠ (r : Int) - 1 := by omega
      simp [t1, hne, ht2]
    have s4 := exec_set (translateProcs P) i dest t1 ht1_m2 rest
    refine ⟨t1.set (-2) (procNum dest : Int), s1.trans (s2.trans (s3.trans s4)), ?_, ?_, ?_⟩
    · simp
    · have hne1 : (-1 : Int) ≠ (r : Int) - 1 := by omega
      simp [t1, hne1, ht1]
    · intro k hk
      have hne2 : ((k : Int) - 1) ≠ -2 := by omega
      simp only [Tape.set_other _ hne2, t1]
      by_cases hkr : k = r
      · subst hkr
        simp [hregs k hk]
      · have hne : ((k : Int) - 1) ≠ ((r : Int) - 1) := by omega
        simp [hne, hkr, hregs k hk]
  | dec r dest =>
    simp only [rmStep, hget, Option.some.injEq, RMConfig.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    have hr : 1 ≤ r := hins.1
    dsimp only [instrsInstrBody]
    simp only [List.append_assoc, List.cons_append]
    have s1 := Steps.move_rights (translateProcs P) r t (-1)
      (.add (-1) :: (List.replicate r (.move (-1)) ++ (instrsSet i dest ++ rest)))
    have haddr : (-1 : Int) + (r : Int) = (r : Int) - 1 := by omega
    rw [haddr] at s1
    have s2 := Steps.add_step (procs := translateProcs P) t ((r : Int) - 1) (-1)
      (List.replicate r (.move (-1)) ++ (instrsSet i dest ++ rest))
    let t1 := t.add ((r : Int) - 1) (-1)
    have s3 := Steps.move_lefts (translateProcs P) r t1 ((r : Int) - 1) (instrsSet i dest ++ rest)
    have hback : (r : Int) - 1 - (r : Int) = -1 := by omega
    rw [hback] at s3
    have ht1_m2 : t1 (-2) = (2 + i : Int) := by
      have hne : (-2 : Int) ≠ (r : Int) - 1 := by omega
      simp [t1, hne, ht2]
    have s4 := exec_set (translateProcs P) i dest t1 ht1_m2 rest
    refine ⟨t1.set (-2) (procNum dest : Int), s1.trans (s2.trans (s3.trans s4)), ?_, ?_, ?_⟩
    · simp
    · have hne1 : (-1 : Int) ≠ (r : Int) - 1 := by omega
      simp [t1, hne1, ht1]
    · intro k hk
      have hne2 : ((k : Int) - 1) ≠ -2 := by omega
      simp only [Tape.set_other _ hne2, t1]
      by_cases hkr : k = r
      · subst hkr
        simp [hregs k hk]; omega
      · have hne : ((k : Int) - 1) ≠ ((r : Int) - 1) := by omega
        simp [hne, hkr, hregs k hk]
  | jump dest =>
    simp only [rmStep, hget, Option.some.injEq, RMConfig.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    dsimp only [instrsInstrBody]
    have s1 := exec_set (translateProcs P) i dest t ht2 rest
    refine ⟨t.set (-2) (procNum dest : Int), s1, ?_, ?_, ?_⟩
    · simp
    · simp [ht1]
    · intro k hk
      have hne2 : ((k : Int) - 1) ≠ -2 := by omega
      simp [hne2, hregs k hk]
  | jnz r yes no =>
    simp only [rmStep, hget, Option.some.injEq, RMConfig.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    have hr : 1 ≤ r := hins.1
    dsimp only [instrsInstrBody]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    -- Step 1: install `no` at cell `-2`
    have s1 := exec_set (translateProcs P) i no t ht2
      (List.replicate r (.move 1) ++ (.staticCall (2 + P.instrs.length + i) ::
        (List.replicate r (.move (-1)) ++ rest)))
    let t1 := t.set (-2) (procNum no : Int)
    -- Step 2: move right `r` to cell `r - 1`
    have s2 := Steps.move_rights (translateProcs P) r t1 (-1)
      (.staticCall (2 + P.instrs.length + i) :: (List.replicate r (.move (-1)) ++ rest))
    have haddr : (-1 : Int) + (r : Int) = (r : Int) - 1 := by omega
    rw [haddr] at s2
    have hcell : t1 ((r : Int) - 1) = regs r := by
      have hne : ((r : Int) - 1) ≠ -2 := by omega
      simp [t1, hne, hregs r hr]
    by_cases hnz : regs r ≠ 0
    · -- Nonzero branch: enter helper `2 + m + i`!
      have hhelp := getProc?_translateProcs_helper P hget
      have s3 := Steps.staticCall_enter t1 ((r : Int) - 1) (2 + P.instrs.length + i)
        (instrsHelperBody (.jnz r yes no)) (List.replicate r (.move (-1)) ++ rest)
        (by rw [hcell]; exact hnz) hhelp
      -- Helper: `<^{r+1}` to `-2`, `U(p(yes) - p(no))`, `>^{r+1}` back to `r - 1`
      dsimp only [instrsHelperBody] at s3
      simp only [List.append_assoc] at s3
      have s4 := Steps.move_lefts (translateProcs P) (r + 1) t1 ((r : Int) - 1)
        (instrsUnary ((procNum yes : Int) - (procNum no : Int)) ++
          (List.replicate (r + 1) (.move 1) ++ (List.replicate r (.move (-1)) ++ rest)))
      have hm2 : (r : Int) - 1 - ((r + 1 : Nat) : Int) = -2 := by omega
      rw [hm2] at s4
      have s5 := exec_unary (translateProcs P) ((procNum yes : Int) - (procNum no : Int)) t1 (-2)
        (List.replicate (r + 1) (.move 1) ++ (List.replicate r (.move (-1)) ++ rest))
      let t2 := t1.add (-2) ((procNum yes : Int) - (procNum no : Int))
      have s6 := Steps.move_rights (translateProcs P) (r + 1) t2 (-2)
        (List.replicate r (.move (-1)) ++ rest)
      have hret : (-2 : Int) + ((r + 1 : Nat) : Int) = (r : Int) - 1 := by omega
      rw [hret] at s6
      have s7 := Steps.move_lefts (translateProcs P) r t2 ((r : Int) - 1) rest
      have hback : (r : Int) - 1 - (r : Int) = -1 := by omega
      rw [hback] at s7
      refine ⟨t2, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))), ?_, ?_, ?_⟩
      · simp [t2, t1, hnz]; omega
      · simp [t2, t1, ht1]
      · intro k hk
        have hne2 : ((k : Int) - 1) ≠ -2 := by omega
        simp [t2, t1, hne2, hregs k hk]
    · -- Zero branch: skip helper, move back `<^r` to `-1`!
      have hrz : regs r = 0 := Classical.byContradiction hnz
      simp only [hrz, ne_eq, not_true_eq_false, ↓reduceIte]
      have hz : t1 ((r : Int) - 1) = 0 := by rw [hcell, hrz]
      have s3 := Steps.staticCall_skip_zero (procs := translateProcs P) t1 ((r : Int) - 1)
        (2 + P.instrs.length + i) (List.replicate r (.move (-1)) ++ rest) hz
      have s4 := Steps.move_lefts (translateProcs P) r t1 ((r : Int) - 1) rest
      have hback : (r : Int) - 1 - (r : Int) = -1 := by omega
      rw [hback] at s4
      refine ⟨t1, s1.trans (s2.trans (s3.trans s4)), ?_, ?_, ?_⟩
      · simp [t1]
      · simp [t1, ht1]
      · intro k hk
        have hne2 : ((k : Int) - 1) ≠ -2 := by omega
        simp [t1, hne2, hregs k hk]

/-- Single-step dispatcher simulation: every register-machine step takes `n ≥ 1` Promo steps
    from the dispatcher invariant back to the dispatcher invariant. -/
theorem simulate_rmStep (P : RMProg) (hwf : P.wf) {c1 c2 : RMConfig}
    (hstep : rmStep P c1 = some c2) {t1 : Tape} (hm1 : TapeMatches t1 c1.pc c1.regs) :
    ∃ n : Nat, ∃ t2 : Tape, 1 ≤ n ∧
      StepN (translateProcs P) n
        ⟨t1, -2, [.staticCall 1, .move 1, .move 1]⟩
        ⟨t2, -2, [.staticCall 1, .move 1, .move 1]⟩ ∧
      TapeMatches t2 c2.pc c2.regs := by
  cases hpc : c1.pc with
  | none => simp [rmStep, hpc] at hstep
  | some i =>
    cases hget : P.instrs[i]? with
    | none => simp [rmStep, hpc, hget] at hstep
    | some ins =>
      rw [hpc] at hm1
      -- Step 1 (explicit 1 step!): staticCall 1 enters dispatcher `@#`
      have hnz : t1 (-2) ≠ 0 := by
        have := hm1.1
        simp only [procNum] at this
        omega
      have step1 : step (translateProcs P) ⟨t1, -2, [.staticCall 1, .move 1, .move 1]⟩ =
          some ⟨t1, -2, [.dynCall 1, .staticCall 1, .move 1, .move 1]⟩ := by
        simp [step, hnz, getProc?_translateProcs_1, instrsDispatcher]
      -- Step 2: dynCall 1 reads `t1 (-2) = 2 + i`, moves to `-1`, enters proc `2 + i`
      have hproc : getProc? (translateProcs P) (2 + i) =
          some (instrsInstrBody P.instrs.length i ins) :=
        getProc?_translateProcs_instr P hget
      have s2 : Steps (translateProcs P)
          ⟨t1, -2, [.dynCall 1, .staticCall 1, .move 1, .move 1]⟩
          ⟨t1, -1, instrsInstrBody P.instrs.length i ins ++
            [.schedMove 1, .staticCall 1, .move 1, .move 1]⟩ := by
        have hguard : t1 ((-2 : Int) + (1 : Nat)) ≠ 0 := by
          have heq : (-2 : Int) + ((1 : Nat) : Int) = -1 := by omega
          rw [heq, hm1.2.1]
          omega
        have sd := Steps.dynCall_enter (procs := translateProcs P) t1 (-2) 1 (2 + i)
          (instrsInstrBody P.instrs.length i ins) [.staticCall 1, .move 1, .move 1]
          hm1.1 hguard hproc
        have heq : (-2 : Int) + ((1 : Nat) : Int) = -1 := by omega
        rw [heq] at sd
        exact sd
      -- Step 3: execute instruction body `2 + i`
      cases c1 with
      | mk pc1 regs1 =>
        simp at hpc
        subst hpc
        cases c2 with
        | mk pc2 regs2 =>
          rcases exec_instrBody P hwf hget hstep hm1 [.schedMove 1, .staticCall 1, .move 1, .move 1]
            with ⟨t2, s3, hm2⟩
          -- Step 4: scheduled left move returns from `-1` to `-2`
          have s4 : Steps (translateProcs P)
              ⟨t2, -1, [.schedMove 1, .staticCall 1, .move 1, .move 1]⟩
              ⟨t2, -2, [.staticCall 1, .move 1, .move 1]⟩ := by
            have sm := Steps.schedMove_step (procs := translateProcs P) t2 (-1) 1
              [.staticCall 1, .move 1, .move 1]
            have heq : (-1 : Int) - (1 : Nat) = -2 := by omega
            rw [heq] at sm
            exact sm
          rcases s2.trans (s3.trans s4) with ⟨m, hm⟩
          exact ⟨m + 1, t2, Nat.succ_pos m, .tail step1 hm, hm2⟩

/-- Multi-step simulation: `k` register-machine steps take `n ≥ k` Promo steps. -/
theorem simulate_rmStepN (P : RMProg) (hwf : P.wf) {k : Nat} {c1 c2 : RMConfig}
    (hrun : RMStepN P k c1 c2) {t1 : Tape} (hm1 : TapeMatches t1 c1.pc c1.regs) :
    ∃ n : Nat, ∃ t2 : Tape, k ≤ n ∧
      StepN (translateProcs P) n
        ⟨t1, -2, [.staticCall 1, .move 1, .move 1]⟩
        ⟨t2, -2, [.staticCall 1, .move 1, .move 1]⟩ ∧
      TapeMatches t2 c2.pc c2.regs := by
  induction hrun generalizing t1 with
  | refl _ =>
    exact ⟨0, t1, Nat.le_refl 0, .refl _, hm1⟩
  | tail hs _ ih =>
    rcases simulate_rmStep P hwf hs hm1 with ⟨n1, t_mid, hn1, hstep1, hm_mid⟩
    rcases ih hm_mid with ⟨n2, t2, hn2, hstep2, hm2⟩
    exact ⟨n1 + n2, t2, by omega, hstep1.trans hstep2, hm2⟩

/-- Final exit: when `pc = none`, cell `-2` is `0`, so `#` skips and `>>` lands on `R₁` (cell `0`). -/
private theorem exec_halt_finish (P : RMProg) {t : Tape} {regs : Regs}
    (hm : TapeMatches t none regs) :
    Steps (translateProcs P) ⟨t, -2, [.staticCall 1, .move 1, .move 1]⟩ ⟨t, 0, []⟩ ∧
    t 0 = regs 1 := by
  have hz : t (-2) = 0 := hm.1
  have s1 := Steps.staticCall_skip_zero (procs := translateProcs P) t (-2) 1 [.move 1, .move 1] hz
  have s2 := Steps.move_step (procs := translateProcs P) t (-2) 1 [.move 1]
  have s3 := Steps.move_step (procs := translateProcs P) t (-2 + 1) 1 []
  have h0 : (-2 : Int) + 1 + 1 = 0 := by omega
  rw [h0] at s3
  refine ⟨s1.trans (s2.trans s3), ?_⟩
  simpa using hm.2.2 1 (Nat.le_refl 1)

/-- Forward halting simulation: if `P` halts on `inp` with `out`, so does `translate P`. -/
theorem translate_halts {P : RMProg} (hwf : P.wf) {inp out : Int}
    (hh : RMHaltsWith P inp out) : HaltsWith (translate P) inp out := by
  rcases hh with ⟨regs', ⟨k, hk⟩, hout⟩
  unfold HaltsWith
  rw [decode_translate P hwf]
  dsimp only [initConfig, getProc?_translateProcs_0, Option.getD_some]
  rcases exec_init P inp with ⟨t0, hinit, hm0⟩
  rcases simulate_rmStepN P hwf hk hm0 with ⟨n, t', _, hsim, hm'⟩
  rcases exec_halt_finish P hm' with ⟨hfin, ht0⟩
  exact ⟨⟨t', 0, []⟩, Steps.trans hinit (Steps.trans ⟨n, hsim⟩ hfin), rfl, by
    simpa [hout] using ht0⟩

/-- Helper: if a configuration reaches another in `n ≥ N` steps, it takes at least `N` steps. -/
private theorem stepN_prefix {procs : List Body} {n N : Nat} {c1 c2 : Config}
    (h : StepN procs n c1 c2) (hle : N ≤ n) : ∃ c, StepN procs N c1 c := by
  induction N generalizing n c1 with
  | zero => exact ⟨c1, .refl c1⟩
  | succ k ih =>
    cases h with
    | refl _ => omega
    | tail hs hrest =>
      rcases ih hrest (by omega) with ⟨c, hc⟩
      exact ⟨c, .tail hs hc⟩

/-- Forward divergence simulation: if `P` diverges on `inp`, so does `translate P`. -/
theorem translate_diverges {P : RMProg} (hwf : P.wf) {inp : Int}
    (hd : RMDiverges P inp) : Diverges (translate P) inp := by
  unfold Diverges
  rw [decode_translate P hwf]
  dsimp only [initConfig, getProc?_translateProcs_0, Option.getD_some]
  rcases exec_init P inp with ⟨t0, ⟨n0, hinit⟩, hm0⟩
  intro N
  rcases hd N with ⟨c', hrm⟩
  rcases simulate_rmStepN P hwf hrm hm0 with ⟨n, t', hge, hsim, _⟩
  exact stepN_prefix (hinit.trans hsim) (by omega)

/-- Exact halting equivalence between `P` and `translate P`. -/
theorem translate_halts_iff {P : RMProg} (hwf : P.wf) (inp out : Int) :
    HaltsWith (translate P) inp out ↔ RMHaltsWith P inp out := by
  constructor
  · intro hh
    rcases rm_halts_or_diverges hwf inp with ⟨out', hh'⟩ | hd'
    · have hp := translate_halts hwf hh'
      have heq := haltsWith_unique hh hp
      subst heq
      exact hh'
    · exfalso
      exact not_halts_and_diverges hh (translate_diverges hwf hd')
  · exact translate_halts hwf

/-- Exact divergence equivalence between `P` and `translate P`. -/
theorem translate_diverges_iff {P : RMProg} (hwf : P.wf) (inp : Int) :
    Diverges (translate P) inp ↔ RMDiverges P inp := by
  constructor
  · intro hd
    rcases rm_halts_or_diverges hwf inp with ⟨out', hh'⟩ | hd'
    · exfalso
      exact not_halts_and_diverges (translate_halts hwf hh') hd
    · exact hd'
  · exact translate_diverges hwf

/-! ## 5. Native Signed Integer Bijection and Input/Output Adapters -/

/-- Canonical bijection `e : Int → Nat` enumerating `0, +1, -1, +2, -2, ...`:
    `0 ↦ 0`, `k > 0 ↦ 2k - 1`, `-k (k > 0) ↦ 2k`. -/
def encodeInt (x : Int) : Nat :=
  if x = 0 then 0
  else if 0 < x then 2 * x.toNat - 1
  else 2 * (-x).toNat

/-- Inverse bijection `e⁻¹ : Nat → Int`:
    `0 ↦ 0`, `2k + 1 ↦ k + 1`, `2k + 2 ↦ -(k + 1)`. -/
def decodeInt (n : Nat) : Int :=
  if n = 0 then 0
  else if n % 2 = 1 then ((n + 1) / 2 : Nat)
  else -(((n / 2 : Nat) : Int))

theorem decodeInt_encodeInt (x : Int) : decodeInt (encodeInt x) = x := by
  unfold encodeInt decodeInt
  by_cases h0 : x = 0
  · subst h0; rfl
  · simp only [h0, ↓reduceIte]
    by_cases hp : 0 < x
    · simp only [hp, ↓reduceIte]
      have hne : 2 * x.toNat - 1 ≠ 0 := by omega
      have hodd : (2 * x.toNat - 1) % 2 = 1 := by omega
      simp only [hne, hodd, ↓reduceIte]
      omega
    · simp only [hp, ↓reduceIte]
      have hne : 2 * (-x).toNat ≠ 0 := by omega
      have heven : (2 * (-x).toNat) % 2 ≠ 1 := by omega
      simp only [hne, heven, ↓reduceIte]
      omega

theorem encodeInt_decodeInt (n : Nat) : encodeInt (decodeInt n) = n := by
  unfold decodeInt encodeInt
  by_cases h0 : n = 0
  · subst h0; rfl
  · simp only [h0, ↓reduceIte]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hpos : (0 : Int) < (((n + 1) / 2 : Nat) : Int) := by omega
      have hne : (((n + 1) / 2 : Nat) : Int) ≠ 0 := by omega
      simp only [hne, hpos, ↓reduceIte]
      omega
    · simp only [hodd, ↓reduceIte]
      have hneg : ¬ (0 : Int) < -(((n / 2 : Nat) : Int)) := by omega
      have hne : -(((n / 2 : Nat) : Int)) ≠ 0 := by omega
      simp only [hne, hneg, ↓reduceIte]
      omega

/-- Maximum register index referenced by an instruction (at least 1). -/
def RMInstr.maxReg : RMInstr → Nat
  | .inc r _ => max 1 r
  | .dec r _ => max 1 r
  | .jump _ => 1
  | .jnz r _ _ => max 1 r

/-- Maximum register index referenced by a program (at least 1). -/
def RMProg.maxReg (P : RMProg) : Nat :=
  P.instrs.foldl (fun acc ins => max acc ins.maxReg) 1

private theorem foldl_max_ge (xs : List RMInstr) (acc : Nat) :
    acc ≤ xs.foldl (fun a ins => max a ins.maxReg) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons ins rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left acc ins.maxReg) (ih _)

private theorem foldl_max_mem (xs : List RMInstr) (acc : Nat) {ins : RMInstr} (hmem : ins ∈ xs) :
    RMInstr.maxReg ins ≤ xs.foldl (fun a i => max a (RMInstr.maxReg i)) acc := by
  induction xs generalizing acc with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right acc (RMInstr.maxReg ins)) (foldl_max_ge tl _)
    · exact ih _ htl

theorem RMProg.maxReg_ge_one (P : RMProg) : 1 ≤ P.maxReg :=
  foldl_max_ge P.instrs 1

theorem RMProg.instr_maxReg_le (P : RMProg) {i : Nat} {ins : RMInstr}
    (hget : P.instrs[i]? = some ins) : ins.maxReg ≤ P.maxReg :=
  foldl_max_mem P.instrs 1 (List.mem_of_getElem? hget)

/-- Any single step of `P` leaves every register `r > P.maxReg` unchanged. -/
theorem rmStep_preserves_gt_maxReg {P : RMProg} {c1 c2 : RMConfig}
    (hstep : rmStep P c1 = some c2) {r : Nat} (hr : P.maxReg < r) :
    c2.regs r = c1.regs r := by
  cases hpc : c1.pc with
  | none => simp [rmStep, hpc] at hstep
  | some i =>
    cases hget : P.instrs[i]? with
    | none => simp [rmStep, hpc, hget] at hstep
    | some ins =>
      have hle := P.instr_maxReg_le hget
      simp only [rmStep, hpc, hget] at hstep
      cases ins with
      | inc reg next =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hne : r ≠ reg := by
          dsimp only [RMInstr.maxReg] at hle
          omega
        simp [hne]
      | dec reg next =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hne : r ≠ reg := by
          dsimp only [RMInstr.maxReg] at hle
          omega
        simp [hne]
      | jump next =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        rfl
      | jnz reg yes no =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        rfl

/-- Relocate a label of the core program `P`: `some j ↦ some (22 + j)`, `none ↦ some (22 + m)`. -/
def coreLabel (m : Nat) : Option Nat → Option Nat
  | none => some (22 + m)
  | some j => some (22 + j)

def relocateInstr (m : Nat) : RMInstr → RMInstr
  | .inc r next => .inc r (coreLabel m next)
  | .dec r next => .dec r (coreLabel m next)
  | .jump next => .jump (coreLabel m next)
  | .jnz r yes no => .jnz r (coreLabel m yes) (coreLabel m no)

/-- The 22-instruction input encoder adapter (`UNIVERSALITY.md` / `register_translation.py`). -/
def encodeAdapterInstrs (I T : Nat) (coreEntry : Option Nat) : List RMInstr :=
  [ -- 0: start
    .jnz 1 (some 1) coreEntry,
    -- 1..9: down phase (subtract I from R₁)
    .inc I (some 2),
    .dec 1 (some 3),
    .inc T (some 4),
    .dec I (some 5),
    .jnz I (some 2) (some 6),
    .inc I (some 7),
    .dec T (some 8),
    .jnz T (some 6) (some 9),
    .jnz 1 (some 10) (some 19),
    -- 10..18: up phase (add I to R₁)
    .inc I (some 11),
    .inc 1 (some 12),
    .inc T (some 13),
    .dec I (some 14),
    .jnz I (some 11) (some 15),
    .inc I (some 16),
    .dec T (some 17),
    .jnz T (some 15) (some 18),
    .jnz 1 (some 1) (some 19),
    -- 19..21: copy I into zero R₁
    .inc 1 (some 20),
    .dec I (some 21),
    .jnz I (some 19) coreEntry ]

/-- The 12-instruction output decoder adapter placed starting at label `D = 22 + m`. -/
def decodeAdapterInstrs (D I : Nat) : List RMInstr :=
  [ -- D+0: pair
    .jnz 1 (some (D + 1)) (some (D + 9)),
    -- D+1: first
    .dec 1 (some (D + 2)),
    -- D+2: parity
    .jnz 1 (some (D + 3)) (some (D + 5)),
    -- D+3: second
    .dec 1 (some (D + 4)),
    -- D+4: count
    .inc I (some D),
    -- D+5: odd
    .inc 1 (some (D + 6)),
    -- D+6: positive
    .jnz I (some (D + 7)) none,
    -- D+7: positive unit
    .inc 1 (some (D + 8)),
    -- D+8: positive take
    .dec I (some (D + 6)),
    -- D+9: even
    .jnz I (some (D + 10)) none,
    -- D+10: even unit
    .dec 1 (some (D + 11)),
    -- D+11: even take
    .dec I (some (D + 9)) ]

/-- Wrap a register program `P` on natural codes with native signed `Int` input/output adapters. -/
def wrapSigned (P : RMProg) : RMProg :=
  { instrs := encodeAdapterInstrs (P.maxReg + 1) (P.maxReg + 2) (coreLabel P.instrs.length P.entry) ++
              P.instrs.map (relocateInstr P.instrs.length) ++
              decodeAdapterInstrs (22 + P.instrs.length) (P.maxReg + 1)
    entry := some 0 }

/-- Compile a natural-code register machine into a native signed `Int → Int` xPromo program. -/
def translateSigned (P : RMProg) : String :=
  translate (wrapSigned P)

theorem wrapSigned_len (P : RMProg) :
    (wrapSigned P).instrs.length = 22 + P.instrs.length + 12 := by
  simp only [wrapSigned, List.length_append, List.length_map,
    encodeAdapterInstrs, decodeAdapterInstrs, List.length_cons, List.length_nil]

theorem wrapSigned_wf {P : RMProg} (hwf : P.wf) : (wrapSigned P).wf := by
  have hlen := wrapSigned_len P
  have hI : 1 ≤ P.maxReg + 1 := by omega
  have hT : 1 ≤ P.maxReg + 2 := by omega
  have hce : ∀ j, coreLabel P.instrs.length P.entry = some j → j < (wrapSigned P).instrs.length := by
    intro j hj
    cases he : P.entry with
    | none =>
      simp [coreLabel, he] at hj; omega
    | some e =>
      have := hwf.1 e he
      simp [coreLabel, he] at hj; omega
  constructor
  · intro j hj
    simp [wrapSigned] at hj
    omega
  · intro i ins hget
    unfold wrapSigned at hget
    rw [List.append_assoc] at hget
    by_cases h1 : i < 22
    · rw [List.getElem?_append_left (by simp [encodeAdapterInstrs]; omega)] at hget
      -- Check each of the 22 encoder instructions
      have hlen2 : (wrapSigned P).instrs.length = 22 + P.instrs.length + 12 := hlen
      match i, h1, hget with
      | 0, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨by omega, fun j hj => by cases hj; omega, hce⟩
      | 1, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega⟩
      | 2, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨by omega, fun j hj => by cases hj; omega⟩
      | 3, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hT, fun j hj => by cases hj; omega⟩
      | 4, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega⟩
      | 5, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
      | 6, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega⟩
      | 7, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hT, fun j hj => by cases hj; omega⟩
      | 8, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hT, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
      | 9, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨by omega, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
      | 10, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega⟩
      | 11, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨by omega, fun j hj => by cases hj; omega⟩
      | 12, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hT, fun j hj => by cases hj; omega⟩
      | 13, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega⟩
      | 14, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
      | 15, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega⟩
      | 16, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hT, fun j hj => by cases hj; omega⟩
      | 17, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hT, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
      | 18, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨by omega, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
      | 19, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨by omega, fun j hj => by cases hj; omega⟩
      | 20, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega⟩
      | 21, _, h =>
        simp [encodeAdapterInstrs] at h; subst h
        exact ⟨hI, fun j hj => by cases hj; omega, hce⟩
    · rw [List.getElem?_append_right (by simp [encodeAdapterInstrs]; omega)] at hget
      have helen : (encodeAdapterInstrs (P.maxReg + 1) (P.maxReg + 2)
        (coreLabel P.instrs.length P.entry)).length = 22 := rfl
      rw [helen] at hget
      by_cases h2 : i - 22 < P.instrs.length
      · rw [List.getElem?_append_left (by simp [h2])] at hget
        rw [List.getElem?_map] at hget
        cases hcore : P.instrs[i - 22]? with
        | none => rw [hcore] at hget; cases hget
        | some orig =>
          rw [hcore] at hget
          injection hget with eq
          subst eq
          have horig := hwf.2 (i - 22) orig hcore
          have hcl : ∀ opt j, (∀ k, opt = some k → k < P.instrs.length) →
              coreLabel P.instrs.length opt = some j → j < (wrapSigned P).instrs.length := by
            intro opt j hopt hj
            cases opt with
            | none => simp [coreLabel] at hj; omega
            | some k => have := hopt k rfl; simp [coreLabel] at hj; omega
          cases orig with
          | inc r next => exact ⟨horig.1, fun j hj => hcl next j horig.2 hj⟩
          | dec r next => exact ⟨horig.1, fun j hj => hcl next j horig.2 hj⟩
          | jump next => exact fun j hj => hcl next j horig hj
          | jnz r yes no =>
            exact ⟨horig.1, fun j hj => hcl yes j horig.2.1 hj, fun j hj => hcl no j horig.2.2 hj⟩
      · rw [List.getElem?_append_right (by simp; omega)] at hget
        simp only [List.length_map] at hget
        have hidx : i - 22 - P.instrs.length < 12 := by
          by_cases hlt : i - 22 - P.instrs.length < 12
          · exact hlt
          · rw [List.getElem?_eq_none (by simp [decodeAdapterInstrs]; omega)] at hget
            cases hget
        match hk : i - 22 - P.instrs.length, hidx, hget with
        | 0, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨by omega, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
        | 1, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨by omega, fun j hj => by cases hj; omega⟩
        | 2, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨by omega, fun j hj => by cases hj; omega, fun j hj => by cases hj; omega⟩
        | 3, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨by omega, fun j hj => by cases hj; omega⟩
        | 4, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨hI, fun j hj => by cases hj; omega⟩
        | 5, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨by omega, fun j hj => by cases hj; omega⟩
        | 6, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨hI, fun j hj => by cases hj; omega, fun j hj => by cases hj⟩
        | 7, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨by omega, fun j hj => by cases hj; omega⟩
        | 8, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨hI, fun j hj => by cases hj; omega⟩
        | 9, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨hI, fun j hj => by cases hj; omega, fun j hj => by cases hj⟩
        | 10, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨by omega, fun j hj => by cases hj; omega⟩
        | 11, _, h =>
          simp [decodeAdapterInstrs] at h; subst h
          exact ⟨hI, fun j hj => by cases hj; omega⟩

/-! ### Lookup helpers for `wrapSigned P` -/

private theorem wrapSigned_get_enc (P : RMProg) {i : Nat} (hi : i < 22) :
    (wrapSigned P).instrs[i]? =
      (encodeAdapterInstrs (P.maxReg + 1) (P.maxReg + 2)
        (coreLabel P.instrs.length P.entry))[i]? := by
  unfold wrapSigned
  rw [List.append_assoc, List.getElem?_append_left (by simp [encodeAdapterInstrs]; omega)]

private theorem wrapSigned_get_core (P : RMProg) {i : Nat} {ins : RMInstr}
    (hget : P.instrs[i]? = some ins) :
    (wrapSigned P).instrs[22 + i]? = some (relocateInstr P.instrs.length ins) := by
  have hi : i < P.instrs.length := by
    by_cases h : i < P.instrs.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
  unfold wrapSigned
  rw [List.append_assoc, List.getElem?_append_right (by simp [encodeAdapterInstrs])]
  have helen : (encodeAdapterInstrs (P.maxReg + 1) (P.maxReg + 2)
    (coreLabel P.instrs.length P.entry)).length = 22 := rfl
  rw [helen, Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hi]),
    List.getElem?_map, hget]
  rfl

private theorem wrapSigned_get_dec (P : RMProg) {k : Nat} (hk : k < 12) :
    (wrapSigned P).instrs[22 + P.instrs.length + k]? =
      (decodeAdapterInstrs (22 + P.instrs.length) (P.maxReg + 1))[k]? := by
  unfold wrapSigned
  have hlen : (encodeAdapterInstrs (P.maxReg + 1) (P.maxReg + 2)
      (coreLabel P.instrs.length P.entry) ++ P.instrs.map (relocateInstr P.instrs.length)).length =
      22 + P.instrs.length := by
    simp only [List.length_append, List.length_map, encodeAdapterInstrs,
      List.length_cons, List.length_nil]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

/-! ### Adapter execution lemmas -/

/-- Helper: inner loop `2..5` transfers `k` units from `I` to `T` while decrementing `R₁` by `k`. -/
private theorem enc_down_transfer (P : RMProg) (k : Nat) (hk : 1 ≤ k)
    (regs : Regs) (hI : regs (P.maxReg + 1) = (k : Int)) :
    RMSteps (wrapSigned P) ⟨some 2, regs⟩
      ⟨some 6, ((regs.set 1 (regs 1 - k)).set (P.maxReg + 2) (regs (P.maxReg + 2) + k)).set
        (P.maxReg + 1) 0⟩ := by
  have hmax : P.maxReg ≠ 0 := by have := P.maxReg_ge_one; omega
  induction k generalizing regs with
  | zero => omega
  | succ j ih =>
    have s2 : rmStep (wrapSigned P) ⟨some 2, regs⟩ = some ⟨some 3, regs.set 1 (regs 1 - 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r1 := regs.set 1 (regs 1 - 1)
    have s3 : rmStep (wrapSigned P) ⟨some 3, r1⟩ =
        some ⟨some 4, r1.set (P.maxReg + 2) (r1 (P.maxReg + 2) + 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r2 := r1.set (P.maxReg + 2) (r1 (P.maxReg + 2) + 1)
    have s4 : rmStep (wrapSigned P) ⟨some 4, r2⟩ =
        some ⟨some 5, r2.set (P.maxReg + 1) (r2 (P.maxReg + 1) - 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r3 := r2.set (P.maxReg + 1) (r2 (P.maxReg + 1) - 1)
    have hr3I : r3 (P.maxReg + 1) = (j : Int) := by
      simp [r3, r2, r1, Regs.set, hmax, hI]
    cases j with
    | zero =>
      have s5 : rmStep (wrapSigned P) ⟨some 5, r3⟩ = some ⟨some 6, r3⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hr3I]
      have hreg : r3 = ((regs.set 1 (regs 1 - ((1 : Nat) : Int))).set (P.maxReg + 2)
          (regs (P.maxReg + 2) + ((1 : Nat) : Int))).set (P.maxReg + 1) 0 := by
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp [hr3I]
        · by_cases haT : a = P.maxReg + 2
          · subst haT; simp [r3, r2, r1, Regs.set, hmax]
          · by_cases ha1 : a = 1
            · subst ha1; simp [r3, r2, r1, Regs.set, hmax]
            · simp [r3, r2, r1, Regs.set, haI, haT, ha1]
      rw [← hreg]
      exact (RMSteps.single s2).trans ((RMSteps.single s3).trans ((RMSteps.single s4).trans (RMSteps.single s5)))
    | succ m =>
      have hnz : r3 (P.maxReg + 1) ≠ 0 := by omega
      have s5 : rmStep (wrapSigned P) ⟨some 5, r3⟩ = some ⟨some 2, r3⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hnz]
      have hrec := ih (by omega) r3 hr3I
      have hreg : ((r3.set 1 (r3 1 - ((m + 1 : Nat) : Int))).set (P.maxReg + 2)
          (r3 (P.maxReg + 2) + ((m + 1 : Nat) : Int))).set (P.maxReg + 1) 0 =
          ((regs.set 1 (regs 1 - ((m + 1 + 1 : Nat) : Int))).set (P.maxReg + 2)
          (regs (P.maxReg + 2) + ((m + 1 + 1 : Nat) : Int))).set (P.maxReg + 1) 0 := by
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp
        · by_cases haT : a = P.maxReg + 2
          · subst haT; simp [r3, r2, r1, Regs.set, hmax]; omega
          · by_cases ha1 : a = 1
            · subst ha1; simp [r3, r2, r1, Regs.set, hmax]; omega
            · simp [r3, r2, r1, Regs.set, haI, haT, ha1]
      rw [← hreg]
      exact (RMSteps.single s2).trans ((RMSteps.single s3).trans ((RMSteps.single s4).trans
        ((RMSteps.single s5).trans hrec)))

/-- Helper: restore loop `6..8` (and identical `15..17`) moves `k ≥ 1` units from `T` back to `I`. -/
private theorem enc_restore (P : RMProg) (base : Nat) (hbase : base = 6 ∨ base = 15)
    (k : Nat) (hk : 1 ≤ k) (regs : Regs) (hT : regs (P.maxReg + 2) = (k : Int)) :
    RMSteps (wrapSigned P) ⟨some base, regs⟩
      ⟨some (base + 3), (regs.set (P.maxReg + 1) (regs (P.maxReg + 1) + k)).set
        (P.maxReg + 2) 0⟩ := by
  induction k generalizing regs with
  | zero => omega
  | succ j ih =>
    have s0 : rmStep (wrapSigned P) ⟨some base, regs⟩ =
        some ⟨some (base + 1), regs.set (P.maxReg + 1) (regs (P.maxReg + 1) + 1)⟩ := by
      rcases hbase with rfl | rfl <;>
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r1 := regs.set (P.maxReg + 1) (regs (P.maxReg + 1) + 1)
    have s1 : rmStep (wrapSigned P) ⟨some (base + 1), r1⟩ =
        some ⟨some (base + 2), r1.set (P.maxReg + 2) (r1 (P.maxReg + 2) - 1)⟩ := by
      rcases hbase with rfl | rfl <;>
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r2 := r1.set (P.maxReg + 2) (r1 (P.maxReg + 2) - 1)
    have hr2T : r2 (P.maxReg + 2) = (j : Int) := by
      simp [r2, r1, hT]
    cases j with
    | zero =>
      have s2 : rmStep (wrapSigned P) ⟨some (base + 2), r2⟩ = some ⟨some (base + 3), r2⟩ := by
        rcases hbase with rfl | rfl <;>
          simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hr2T]
      have hreg : r2 = (regs.set (P.maxReg + 1) (regs (P.maxReg + 1) + ((1 : Nat) : Int))).set
          (P.maxReg + 2) 0 := by
        funext a
        by_cases haT : a = P.maxReg + 2
        · subst haT; simp [hr2T]
        · by_cases haI : a = P.maxReg + 1
          · subst haI; simp [r2, r1, Regs.set]
          · simp [r2, r1, Regs.set, haT, haI]
      rw [← hreg]
      exact (RMSteps.single s0).trans ((RMSteps.single s1).trans (RMSteps.single s2))
    | succ m =>
      have hnz : r2 (P.maxReg + 2) ≠ 0 := by omega
      have s2 : rmStep (wrapSigned P) ⟨some (base + 2), r2⟩ = some ⟨some base, r2⟩ := by
        rcases hbase with rfl | rfl <;>
          simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hnz]
      have hrec := ih (by omega) r2 hr2T
      have hreg : (r2.set (P.maxReg + 1) (r2 (P.maxReg + 1) + ((m + 1 : Nat) : Int))).set
          (P.maxReg + 2) 0 =
          (regs.set (P.maxReg + 1) (regs (P.maxReg + 1) + ((m + 1 + 1 : Nat) : Int))).set
          (P.maxReg + 2) 0 := by
        funext a
        by_cases haT : a = P.maxReg + 2
        · subst haT; simp
        · by_cases haI : a = P.maxReg + 1
          · subst haI; simp [r2, r1, Regs.set]; omega
          · simp [r2, r1, Regs.set, haT, haI]
      rw [← hreg]
      exact (RMSteps.single s0).trans ((RMSteps.single s1).trans ((RMSteps.single s2).trans hrec))

/-- Helper: inner loop `11..14` transfers `k` units from `I` to `T` while incrementing `R₁` by `k`. -/
private theorem enc_up_transfer (P : RMProg) (k : Nat) (hk : 1 ≤ k)
    (regs : Regs) (hI : regs (P.maxReg + 1) = (k : Int)) :
    RMSteps (wrapSigned P) ⟨some 11, regs⟩
      ⟨some 15, ((regs.set 1 (regs 1 + k)).set (P.maxReg + 2) (regs (P.maxReg + 2) + k)).set
        (P.maxReg + 1) 0⟩ := by
  have hmax : P.maxReg ≠ 0 := by have := P.maxReg_ge_one; omega
  induction k generalizing regs with
  | zero => omega
  | succ j ih =>
    have s11 : rmStep (wrapSigned P) ⟨some 11, regs⟩ = some ⟨some 12, regs.set 1 (regs 1 + 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r1 := regs.set 1 (regs 1 + 1)
    have s12 : rmStep (wrapSigned P) ⟨some 12, r1⟩ =
        some ⟨some 13, r1.set (P.maxReg + 2) (r1 (P.maxReg + 2) + 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r2 := r1.set (P.maxReg + 2) (r1 (P.maxReg + 2) + 1)
    have s13 : rmStep (wrapSigned P) ⟨some 13, r2⟩ =
        some ⟨some 14, r2.set (P.maxReg + 1) (r2 (P.maxReg + 1) - 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r3 := r2.set (P.maxReg + 1) (r2 (P.maxReg + 1) - 1)
    have hr3I : r3 (P.maxReg + 1) = (j : Int) := by
      simp [r3, r2, r1, Regs.set, hmax, hI]
    cases j with
    | zero =>
      have s14 : rmStep (wrapSigned P) ⟨some 14, r3⟩ = some ⟨some 15, r3⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hr3I]
      have hreg : r3 = ((regs.set 1 (regs 1 + ((1 : Nat) : Int))).set (P.maxReg + 2)
          (regs (P.maxReg + 2) + ((1 : Nat) : Int))).set (P.maxReg + 1) 0 := by
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp [hr3I]
        · by_cases haT : a = P.maxReg + 2
          · subst haT; simp [r3, r2, r1, Regs.set, hmax]
          · by_cases ha1 : a = 1
            · subst ha1; simp [r3, r2, r1, Regs.set, hmax]
            · simp [r3, r2, r1, Regs.set, haI, haT, ha1]
      rw [← hreg]
      exact (RMSteps.single s11).trans ((RMSteps.single s12).trans ((RMSteps.single s13).trans (RMSteps.single s14)))
    | succ m =>
      have hnz : r3 (P.maxReg + 1) ≠ 0 := by omega
      have s14 : rmStep (wrapSigned P) ⟨some 14, r3⟩ = some ⟨some 11, r3⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hnz]
      have hrec := ih (by omega) r3 hr3I
      have hreg : ((r3.set 1 (r3 1 + ((m + 1 : Nat) : Int))).set (P.maxReg + 2)
          (r3 (P.maxReg + 2) + ((m + 1 : Nat) : Int))).set (P.maxReg + 1) 0 =
          ((regs.set 1 (regs 1 + ((m + 1 + 1 : Nat) : Int))).set (P.maxReg + 2)
          (regs (P.maxReg + 2) + ((m + 1 + 1 : Nat) : Int))).set (P.maxReg + 1) 0 := by
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp
        · by_cases haT : a = P.maxReg + 2
          · subst haT; simp [r3, r2, r1, Regs.set, hmax]; omega
          · by_cases ha1 : a = 1
            · subst ha1; simp [r3, r2, r1, Regs.set, hmax]; omega
            · simp [r3, r2, r1, Regs.set, haI, haT, ha1]
      rw [← hreg]
      exact (RMSteps.single s11).trans ((RMSteps.single s12).trans ((RMSteps.single s13).trans
        ((RMSteps.single s14).trans hrec)))

/-- Helper: copy loop `19..21` moves `k ≥ 1` units from `I` into `R₁` and enters `coreEntry`. -/
private theorem enc_copy_I (P : RMProg) (k : Nat) (hk : 1 ≤ k)
    (regs : Regs) (hI : regs (P.maxReg + 1) = (k : Int)) :
    RMSteps (wrapSigned P) ⟨some 19, regs⟩
      ⟨coreLabel P.instrs.length P.entry,
        (regs.set 1 (regs 1 + k)).set (P.maxReg + 1) 0⟩ := by
  have hmax : P.maxReg ≠ 0 := by have := P.maxReg_ge_one; omega
  induction k generalizing regs with
  | zero => omega
  | succ j ih =>
    have s19 : rmStep (wrapSigned P) ⟨some 19, regs⟩ = some ⟨some 20, regs.set 1 (regs 1 + 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r1 := regs.set 1 (regs 1 + 1)
    have s20 : rmStep (wrapSigned P) ⟨some 20, r1⟩ =
        some ⟨some 21, r1.set (P.maxReg + 1) (r1 (P.maxReg + 1) - 1)⟩ := by
      simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
    let r2 := r1.set (P.maxReg + 1) (r1 (P.maxReg + 1) - 1)
    have hr2I : r2 (P.maxReg + 1) = (j : Int) := by
      simp [r2, r1, hmax, hI]
    cases j with
    | zero =>
      have s21 : rmStep (wrapSigned P) ⟨some 21, r2⟩ =
          some ⟨coreLabel P.instrs.length P.entry, r2⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hr2I]
      have hreg : r2 = (regs.set 1 (regs 1 + ((1 : Nat) : Int))).set (P.maxReg + 1) 0 := by
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp [hr2I]
        · by_cases ha1 : a = 1
          · subst ha1; simp [r2, r1, Regs.set, hmax]
          · simp [r2, r1, Regs.set, haI, ha1]
      rw [← hreg]
      exact (RMSteps.single s19).trans ((RMSteps.single s20).trans (RMSteps.single s21))
    | succ m =>
      have hnz : r2 (P.maxReg + 1) ≠ 0 := by omega
      have s21 : rmStep (wrapSigned P) ⟨some 21, r2⟩ = some ⟨some 19, r2⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, hnz]
      have hrec := ih (by omega) r2 hr2I
      have hreg : (r2.set 1 (r2 1 + ((m + 1 : Nat) : Int))).set (P.maxReg + 1) 0 =
          (regs.set 1 (regs 1 + ((m + 1 + 1 : Nat) : Int))).set (P.maxReg + 1) 0 := by
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp
        · by_cases ha1 : a = 1
          · subst ha1; simp [r2, r1, Regs.set]; omega
          · simp [r2, r1, Regs.set, haI, ha1]
      rw [← hreg]
      exact (RMSteps.single s19).trans ((RMSteps.single s20).trans ((RMSteps.single s21).trans hrec))

/-- One complete `down` phase (`1..9`): increments `I` from `i` to `i + 1`, subtracts `i + 1`
    from `R₁`, preserves `T = 0`, and stops at `some 9`. -/
private theorem enc_down_phase (P : RMProg) (i : Nat) (x : Int) :
    let r0 := (Regs.init x).set (P.maxReg + 1) (i : Int)
    let r1 := (Regs.init (x - ((i + 1 : Nat) : Int))).set (P.maxReg + 1) ((i + 1 : Nat) : Int)
    RMSteps (wrapSigned P) ⟨some 1, r0⟩ ⟨some 9, r1⟩ := by
  intro r0 r1
  have hmax : P.maxReg ≠ 0 := by have := P.maxReg_ge_one; omega
  have s1 : rmStep (wrapSigned P) ⟨some 1, r0⟩ =
      some ⟨some 2, r0.set (P.maxReg + 1) (r0 (P.maxReg + 1) + 1)⟩ := by
    simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
  let ra := r0.set (P.maxReg + 1) (r0 (P.maxReg + 1) + 1)
  have hraI : ra (P.maxReg + 1) = ((i + 1 : Nat) : Int) := by
    simp [ra, r0]
  have s2 := enc_down_transfer P (i + 1) (Nat.succ_pos i) ra hraI
  let rb := ((ra.set 1 (ra 1 - ((i + 1 : Nat) : Int))).set (P.maxReg + 2)
    (ra (P.maxReg + 2) + ((i + 1 : Nat) : Int))).set (P.maxReg + 1) 0
  have hrbT : rb (P.maxReg + 2) = ((i + 1 : Nat) : Int) := by
    simp [rb, ra, r0, Regs.set, Regs.init, hmax]
  have s3 := enc_restore P 6 (Or.inl rfl) (i + 1) (Nat.succ_pos i) rb hrbT
  have heq : (rb.set (P.maxReg + 1) (rb (P.maxReg + 1) + ((i + 1 : Nat) : Int))).set
      (P.maxReg + 2) 0 = r1 := by
    funext a
    by_cases haT : a = P.maxReg + 2
    · subst haT; simp [r1, Regs.set, Regs.init]
    · by_cases haI : a = P.maxReg + 1
      · subst haI; simp [r1, rb, Regs.set]
      · by_cases ha1 : a = 1
        · subst ha1; simp [r1, rb, ra, r0, Regs.set, Regs.init, hmax]
        · simp [r1, rb, ra, r0, Regs.set, Regs.init, haT, haI, ha1]
  rw [← heq]
  exact (RMSteps.single s1).trans (s2.trans s3)

/-- One complete `up` phase (`10..18`): increments `I` from `i` to `i + 1`, adds `i + 1`
    to `R₁`, preserves `T = 0`, and stops at `some 18`. -/
private theorem enc_up_phase (P : RMProg) (i : Nat) (x : Int) :
    let r0 := (Regs.init x).set (P.maxReg + 1) (i : Int)
    let r1 := (Regs.init (x + ((i + 1 : Nat) : Int))).set (P.maxReg + 1) ((i + 1 : Nat) : Int)
    RMSteps (wrapSigned P) ⟨some 10, r0⟩ ⟨some 18, r1⟩ := by
  intro r0 r1
  have hmax : P.maxReg ≠ 0 := by have := P.maxReg_ge_one; omega
  have s10 : rmStep (wrapSigned P) ⟨some 10, r0⟩ =
      some ⟨some 11, r0.set (P.maxReg + 1) (r0 (P.maxReg + 1) + 1)⟩ := by
    simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs]
  let ra := r0.set (P.maxReg + 1) (r0 (P.maxReg + 1) + 1)
  have hraI : ra (P.maxReg + 1) = ((i + 1 : Nat) : Int) := by
    simp [ra, r0]
  have s11 := enc_up_transfer P (i + 1) (Nat.succ_pos i) ra hraI
  let rb := ((ra.set 1 (ra 1 + ((i + 1 : Nat) : Int))).set (P.maxReg + 2)
    (ra (P.maxReg + 2) + ((i + 1 : Nat) : Int))).set (P.maxReg + 1) 0
  have hrbT : rb (P.maxReg + 2) = ((i + 1 : Nat) : Int) := by
    simp [rb, ra, r0, Regs.set, Regs.init, hmax]
  have s15 := enc_restore P 15 (Or.inr rfl) (i + 1) (Nat.succ_pos i) rb hrbT
  have heq : (rb.set (P.maxReg + 1) (rb (P.maxReg + 1) + ((i + 1 : Nat) : Int))).set
      (P.maxReg + 2) 0 = r1 := by
    funext a
    by_cases haT : a = P.maxReg + 2
    · subst haT; simp [r1, Regs.set, Regs.init]
    · by_cases haI : a = P.maxReg + 1
      · subst haI; simp [r1, rb, Regs.set]
      · by_cases ha1 : a = 1
        · subst ha1; simp [r1, rb, ra, r0, Regs.set, Regs.init, hmax]
        · simp [r1, rb, ra, r0, Regs.set, Regs.init, haT, haI, ha1]
  rw [← heq]
  exact (RMSteps.single s10).trans (s11.trans s15)

/-- Complete input encoder specification: from `rmInit (wrapSigned P) x`, reaches
    `coreEntry` with `Regs.init (encodeInt x : Int)`. -/
theorem wrapSigned_encode (P : RMProg) (x : Int) :
    RMSteps (wrapSigned P) (rmInit (wrapSigned P) x)
      ⟨coreLabel P.instrs.length P.entry, Regs.init (encodeInt x : Int)⟩ := by
  have hmax : P.maxReg ≠ 0 := by have := P.maxReg_ge_one; omega
  by_cases hx0 : x = 0
  · subst hx0
    have s0 : rmStep (wrapSigned P) (rmInit (wrapSigned P) 0) =
        some ⟨coreLabel P.instrs.length P.entry, Regs.init 0⟩ := by
      simp [rmStep, rmInit, wrapSigned, encodeAdapterInstrs, Regs.init]
    simpa [encodeInt] using RMSteps.single s0
  · have s0 : rmStep (wrapSigned P) (rmInit (wrapSigned P) x) =
        some ⟨some 1, (Regs.init x).set (P.maxReg + 1) 0⟩ := by
      have hreg : (Regs.init x).set (P.maxReg + 1) 0 = Regs.init x := by
        funext a
        by_cases ha : a = P.maxReg + 1
        · subst ha; simp [Regs.set, Regs.init, hmax]
        · simp [Regs.set, ha]
      rw [hreg]
      simp [rmStep, rmInit, wrapSigned, encodeAdapterInstrs, Regs.init, hx0]
    have advance : ∀ k : Nat, (∀ j : Nat, 1 ≤ j → j ≤ k → x ≠ (j : Int) ∧ x ≠ -(j : Int)) →
        RMSteps (wrapSigned P)
          ⟨some 1, (Regs.init x).set (P.maxReg + 1) 0⟩
          ⟨some 1, (Regs.init (x + (k : Int))).set (P.maxReg + 1) ((2 * k : Nat) : Int)⟩ := by
      intro k
      induction k with
      | zero =>
        intro _; simp; exact RMSteps.refl _ _
      | succ m ih =>
        intro havoid
        have hprev := ih (fun j hj1 hj2 => havoid j hj1 (by omega))
        have hd := enc_down_phase P (2 * m) (x + (m : Int))
        have hres1 : x + (m : Int) - ((2 * m + 1 : Nat) : Int) = x - ((m + 1 : Nat) : Int) := by
          omega
        rw [hres1] at hd
        have hne1 : x - ((m + 1 : Nat) : Int) ≠ 0 := by
          have := (havoid (m + 1) (by omega) (Nat.le_refl _)).1
          omega
        have s9 : rmStep (wrapSigned P)
            ⟨some 9, (Regs.init (x - ((m + 1 : Nat) : Int))).set (P.maxReg + 1)
              ((2 * m + 1 : Nat) : Int)⟩ =
            some ⟨some 10, (Regs.init (x - ((m + 1 : Nat) : Int))).set (P.maxReg + 1)
              ((2 * m + 1 : Nat) : Int)⟩ := by
          simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, Regs.set, Regs.init, hmax]; omega
        have hu := enc_up_phase P (2 * m + 1) (x - ((m + 1 : Nat) : Int))
        have hres2 : x - ((m + 1 : Nat) : Int) + ((2 * m + 1 + 1 : Nat) : Int) =
            x + ((m + 1 : Nat) : Int) := by omega
        have h2m : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [hres2, h2m] at hu
        have hne2 : x + ((m + 1 : Nat) : Int) ≠ 0 := by
          have := (havoid (m + 1) (by omega) (Nat.le_refl _)).2
          omega
        have s18 : rmStep (wrapSigned P)
            ⟨some 18, (Regs.init (x + ((m + 1 : Nat) : Int))).set (P.maxReg + 1)
              ((2 * (m + 1) : Nat) : Int)⟩ =
            some ⟨some 1, (Regs.init (x + ((m + 1 : Nat) : Int))).set (P.maxReg + 1)
              ((2 * (m + 1) : Nat) : Int)⟩ := by
          simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, Regs.set, Regs.init, hmax]; omega
        exact hprev.trans (hd.trans ((RMSteps.single s9).trans (hu.trans (RMSteps.single s18))))
    by_cases hpos : 0 < x
    · let k := x.toNat - 1
      have hxk : x = ((k + 1 : Nat) : Int) := by omega
      have hadv := advance k (by intro j hj1 hj2; omega)
      have hd := enc_down_phase P (2 * k) (x + (k : Int))
      have hres0 : x + (k : Int) - ((2 * k + 1 : Nat) : Int) = 0 := by omega
      rw [hres0] at hd
      have s9 : rmStep (wrapSigned P)
          ⟨some 9, (Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 : Nat) : Int)⟩ =
          some ⟨some 19, (Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 : Nat) : Int)⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, Regs.set, Regs.init, hmax]
      have scopy := enc_copy_I P (2 * k + 1) (Nat.succ_pos _)
        ((Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 : Nat) : Int)) (by simp)
      have hfin : (((Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 : Nat) : Int)).set 1
          (((Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 : Nat) : Int)) 1 +
            ((2 * k + 1 : Nat) : Int))).set (P.maxReg + 1) 0 =
          Regs.init (encodeInt x : Int) := by
        have henc : encodeInt x = 2 * k + 1 := by
          unfold encodeInt
          simp only [hx0, hpos, ↓reduceIte]
          omega
        rw [henc]
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp [Regs.set, Regs.init, hmax]
        · by_cases ha1 : a = 1
          · subst ha1; simp [Regs.set, Regs.init, hmax]
          · simp [Regs.set, Regs.init, haI, ha1]
      rw [← hfin]
      exact (RMSteps.single s0).trans (hadv.trans (hd.trans ((RMSteps.single s9).trans scopy)))
    · let k := (-x).toNat - 1
      have hxk : x = -((k + 1 : Nat) : Int) := by omega
      have hadv := advance k (by intro j hj1 hj2; omega)
      have hd := enc_down_phase P (2 * k) (x + (k : Int))
      have hres1 : x + (k : Int) - ((2 * k + 1 : Nat) : Int) = x - ((k + 1 : Nat) : Int) := by
        omega
      rw [hres1] at hd
      have hne1 : x - ((k + 1 : Nat) : Int) ≠ 0 := by omega
      have s9 : rmStep (wrapSigned P)
          ⟨some 9, (Regs.init (x - ((k + 1 : Nat) : Int))).set (P.maxReg + 1)
            ((2 * k + 1 : Nat) : Int)⟩ =
          some ⟨some 10, (Regs.init (x - ((k + 1 : Nat) : Int))).set (P.maxReg + 1)
            ((2 * k + 1 : Nat) : Int)⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, Regs.set, Regs.init, hmax]; omega
      have hu := enc_up_phase P (2 * k + 1) (x - ((k + 1 : Nat) : Int))
      have hres0 : x - ((k + 1 : Nat) : Int) + ((2 * k + 1 + 1 : Nat) : Int) = 0 := by omega
      rw [hres0] at hu
      have s18 : rmStep (wrapSigned P)
          ⟨some 18, (Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 + 1 : Nat) : Int)⟩ =
          some ⟨some 19, (Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 + 1 : Nat) : Int)⟩ := by
        simp [rmStep, wrapSigned_get_enc, encodeAdapterInstrs, Regs.set, Regs.init, hmax]
      have h2k : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      have scopy := enc_copy_I P (2 * k + 2) (by omega)
        ((Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 + 1 : Nat) : Int)) (by simp [h2k])
      have hfin : (((Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 + 1 : Nat) : Int)).set 1
          (((Regs.init 0).set (P.maxReg + 1) ((2 * k + 1 + 1 : Nat) : Int)) 1 +
            ((2 * k + 2 : Nat) : Int))).set (P.maxReg + 1) 0 =
          Regs.init (encodeInt x : Int) := by
        have henc : encodeInt x = 2 * k + 2 := by
          unfold encodeInt
          simp only [hx0, hpos, ↓reduceIte]
          omega
        rw [henc]
        funext a
        by_cases haI : a = P.maxReg + 1
        · subst haI; simp [Regs.set, Regs.init, hmax]
        · by_cases ha1 : a = 1
          · subst ha1; simp [Regs.set, Regs.init, hmax]
          · simp [Regs.set, Regs.init, haI, ha1]
      rw [← hfin]
      exact (RMSteps.single s0).trans (hadv.trans (hd.trans
        ((RMSteps.single s9).trans (hu.trans ((RMSteps.single s18).trans scopy)))))

/-- Core lifting lemma: every `k`-step run of `P` lifts identically to `wrapSigned P`
    (preserving `regs I` and `regs T`). -/
theorem wrapSigned_core_lift (P : RMProg) {k : Nat} {c1 c2 : RMConfig}
    (hrun : RMStepN P k c1 c2) :
    RMStepN (wrapSigned P) k ⟨coreLabel P.instrs.length c1.pc, c1.regs⟩
      ⟨coreLabel P.instrs.length c2.pc, c2.regs⟩ ∧
    (∀ r, P.maxReg < r → c2.regs r = c1.regs r) := by
  induction hrun with
  | refl c => exact ⟨.refl _, fun _ _ => rfl⟩
  | @tail n ca cb cc hs _ ih =>
    have hstep : rmStep (wrapSigned P) ⟨coreLabel P.instrs.length ca.pc, ca.regs⟩ =
        some ⟨coreLabel P.instrs.length cb.pc, cb.regs⟩ := by
      cases hpc : ca.pc with
      | none => simp [rmStep, hpc] at hs
      | some i =>
        cases hget : P.instrs[i]? with
        | none => simp [rmStep, hpc, hget] at hs
        | some ins =>
          simp only [rmStep, hpc, hget] at hs
          have hwget := wrapSigned_get_core P hget
          cases ins with
          | inc r next =>
            simp only [Option.some.injEq] at hs; subst hs
            simp [rmStep, coreLabel, hwget, relocateInstr]
          | dec r next =>
            simp only [Option.some.injEq] at hs; subst hs
            simp [rmStep, coreLabel, hwget, relocateInstr]
          | jump next =>
            simp only [Option.some.injEq] at hs; subst hs
            simp [rmStep, coreLabel, hwget, relocateInstr]
          | jnz r yes no =>
            simp only [Option.some.injEq] at hs; subst hs
            by_cases hnz : ca.regs r ≠ 0
            · simp [rmStep, coreLabel, hwget, relocateInstr, hnz]
            · simp [rmStep, coreLabel, hwget, relocateInstr, hnz]
    refine ⟨.tail hstep ih.1, ?_⟩
    intro r hr
    rw [ih.2 r hr, rmStep_preserves_gt_maxReg hs hr]

/-- Output decoder specification: starting at `D = 22 + m` with `R₁ = n` (`n : Nat`) and `I = 0`,
    halts with `R₁ = decodeInt n`. -/
theorem wrapSigned_decode (P : RMProg) (n : Nat) (regs : Regs)
    (h1 : regs 1 = (n : Int)) (hI : regs (P.maxReg + 1) = 0) :
    ∃ regs' : Regs,
      RMSteps (wrapSigned P) ⟨some (22 + P.instrs.length), regs⟩ ⟨none, regs'⟩ ∧
      regs' 1 = decodeInt n := by
  let D := 22 + P.instrs.length
  let I := P.maxReg + 1
  have h1I : (1 : Nat) ≠ I := by have := P.maxReg_ge_one; omega
  -- Helper: positive rebuild loop `D+6..D+8` adds `k` to `R₁` from `I` and halts.
  have posLoop : ∀ (k : Nat) (r : Regs), r I = (k : Int) →
      ∃ r', RMSteps (wrapSigned P) ⟨some (D + 6), r⟩ ⟨none, r'⟩ ∧ r' 1 = r 1 + (k : Int) := by
    intro k
    induction k with
    | zero =>
      intro r hrI
      have s6 : rmStep (wrapSigned P) ⟨some (D + 6), r⟩ = some ⟨none, r⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, hrI, D, I]
      exact ⟨r, RMSteps.single s6, by simp⟩
    | succ j ih =>
      intro r hrI
      have hnz : r I ≠ 0 := by omega
      have s6 : rmStep (wrapSigned P) ⟨some (D + 6), r⟩ = some ⟨some (D + 7), r⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, hnz, D, I]
      have s7 : rmStep (wrapSigned P) ⟨some (D + 7), r⟩ = some ⟨some (D + 8), r.set 1 (r 1 + 1)⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D]
      let ra := r.set 1 (r 1 + 1)
      have s8 : rmStep (wrapSigned P) ⟨some (D + 8), ra⟩ =
          some ⟨some (D + 6), ra.set I (ra I - 1)⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D, I]
      let rb := ra.set I (ra I - 1)
      have hrbI : rb I = (j : Int) := by simp [rb, ra, h1I.symm, hrI]
      rcases ih rb hrbI with ⟨r', hsteps, hout⟩
      refine ⟨r', (RMSteps.single s6).trans ((RMSteps.single s7).trans
        ((RMSteps.single s8).trans hsteps)), ?_⟩
      rw [hout]
      simp [rb, ra, Regs.set, h1I]
      omega
  -- Helper: even rebuild loop `D+9..D+11` subtracts `k` from `R₁` from `I` and halts.
  have evenLoop : ∀ (k : Nat) (r : Regs), r I = (k : Int) →
      ∃ r', RMSteps (wrapSigned P) ⟨some (D + 9), r⟩ ⟨none, r'⟩ ∧ r' 1 = r 1 - (k : Int) := by
    intro k
    induction k with
    | zero =>
      intro r hrI
      have s9 : rmStep (wrapSigned P) ⟨some (D + 9), r⟩ = some ⟨none, r⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, hrI, D, I]
      exact ⟨r, RMSteps.single s9, by simp⟩
    | succ j ih =>
      intro r hrI
      have hnz : r I ≠ 0 := by omega
      have s9 : rmStep (wrapSigned P) ⟨some (D + 9), r⟩ = some ⟨some (D + 10), r⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, hnz, D, I]
      have s10 : rmStep (wrapSigned P) ⟨some (D + 10), r⟩ = some ⟨some (D + 11), r.set 1 (r 1 - 1)⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D]
      let ra := r.set 1 (r 1 - 1)
      have s11 : rmStep (wrapSigned P) ⟨some (D + 11), ra⟩ =
          some ⟨some (D + 9), ra.set I (ra I - 1)⟩ := by
        simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D, I]
      let rb := ra.set I (ra I - 1)
      have hrbI : rb I = (j : Int) := by simp [rb, ra, h1I.symm, hrI]
      rcases ih rb hrbI with ⟨r', hsteps, hout⟩
      refine ⟨r', (RMSteps.single s9).trans ((RMSteps.single s10).trans
        ((RMSteps.single s11).trans hsteps)), ?_⟩
      rw [hout]
      simp [rb, ra, Regs.set, h1I]
      omega
  -- Helper: pair-counting loop `D+0..D+4` strips `2 * pairs` from `R₁` into `I`.
  have pairLoop : ∀ (rem acc : Nat) (r : Regs), r 1 = (rem : Int) → r I = (acc : Int) →
      ∃ r', RMSteps (wrapSigned P) ⟨some D, r⟩ ⟨none, r'⟩ ∧
        r' 1 = decodeInt (rem + 2 * acc) := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro acc r hr1 hrI
      match rem with
      | 0 =>
        have s0 : rmStep (wrapSigned P) ⟨some D, r⟩ = some ⟨some (D + 9), r⟩ := by
          have := wrapSigned_get_dec P (k := 0) (by omega)
          simp only [Nat.add_zero] at this
          simp [rmStep, this, decodeAdapterInstrs, hr1, D]
        rcases evenLoop acc r hrI with ⟨r', hsteps, hout⟩
        refine ⟨r', (RMSteps.single s0).trans hsteps, ?_⟩
        rw [hout, hr1]
        unfold decodeInt
        cases acc with
        | zero => rfl
        | succ a =>
          have hne : 0 + 2 * (a + 1) ≠ 0 := by omega
          have hev : (0 + 2 * (a + 1)) % 2 ≠ 1 := by omega
          simp only [hne, hev, ↓reduceIte]
          omega
      | 1 =>
        have hnz1 : r 1 ≠ 0 := by omega
        have s0 : rmStep (wrapSigned P) ⟨some D, r⟩ = some ⟨some (D + 1), r⟩ := by
          have := wrapSigned_get_dec P (k := 0) (by omega)
          simp only [Nat.add_zero] at this
          simp [rmStep, this, decodeAdapterInstrs, hnz1, D]
        have s1 : rmStep (wrapSigned P) ⟨some (D + 1), r⟩ = some ⟨some (D + 2), r.set 1 (r 1 - 1)⟩ := by
          simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D]
        let ra := r.set 1 (r 1 - 1)
        have hra1 : ra 1 = 0 := by simp [ra, hr1]
        have s2 : rmStep (wrapSigned P) ⟨some (D + 2), ra⟩ = some ⟨some (D + 5), ra⟩ := by
          simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, hra1, D]
        have s5 : rmStep (wrapSigned P) ⟨some (D + 5), ra⟩ = some ⟨some (D + 6), ra.set 1 (ra 1 + 1)⟩ := by
          simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D]
        let rb := ra.set 1 (ra 1 + 1)
        have hrbI : rb I = (acc : Int) := by simp [rb, ra, h1I.symm, hrI]
        rcases posLoop acc rb hrbI with ⟨r', hsteps, hout⟩
        refine ⟨r', (RMSteps.single s0).trans ((RMSteps.single s1).trans
          ((RMSteps.single s2).trans ((RMSteps.single s5).trans hsteps))), ?_⟩
        rw [hout]
        simp only [rb, Regs.set_self, hra1]
        unfold decodeInt
        have hne : 1 + 2 * acc ≠ 0 := by omega
        have hodd : (1 + 2 * acc) % 2 = 1 := by omega
        simp only [hne, hodd, ↓reduceIte]
        omega
      | k + 2 =>
        have hnz1 : r 1 ≠ 0 := by omega
        have s0 : rmStep (wrapSigned P) ⟨some D, r⟩ = some ⟨some (D + 1), r⟩ := by
          have := wrapSigned_get_dec P (k := 0) (by omega)
          simp only [Nat.add_zero] at this
          simp [rmStep, this, decodeAdapterInstrs, hnz1, D]
        have s1 : rmStep (wrapSigned P) ⟨some (D + 1), r⟩ = some ⟨some (D + 2), r.set 1 (r 1 - 1)⟩ := by
          simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D]
        let ra := r.set 1 (r 1 - 1)
        have hnz2 : ra 1 ≠ 0 := by simp [ra, hr1]; omega
        have s2 : rmStep (wrapSigned P) ⟨some (D + 2), ra⟩ = some ⟨some (D + 3), ra⟩ := by
          simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, hnz2, D]
        have s3 : rmStep (wrapSigned P) ⟨some (D + 3), ra⟩ = some ⟨some (D + 4), ra.set 1 (ra 1 - 1)⟩ := by
          simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D]
        let rb := ra.set 1 (ra 1 - 1)
        have s4 : rmStep (wrapSigned P) ⟨some (D + 4), rb⟩ = some ⟨some D, rb.set I (rb I + 1)⟩ := by
          simp [rmStep, wrapSigned_get_dec, decodeAdapterInstrs, D, I]
        let rc := rb.set I (rb I + 1)
        have hrc1 : rc 1 = (k : Int) := by simp [rc, rb, ra, h1I, hr1]; omega
        have hrcI : rc I = ((acc + 1 : Nat) : Int) := by
          simp [rc, rb, ra, Regs.set, h1I.symm, hrI]
        rcases ih k (by omega) (acc + 1) rc hrc1 hrcI with ⟨r', hsteps, hout⟩
        refine ⟨r', (RMSteps.single s0).trans ((RMSteps.single s1).trans
          ((RMSteps.single s2).trans ((RMSteps.single s3).trans ((RMSteps.single s4).trans hsteps)))), ?_⟩
        rw [hout]
        congr 1
        omega
  simpa using pairLoop n 0 regs h1 hI

/-- Forward halting simulation for native signed integers. -/
theorem translateSigned_halts {P : RMProg} (hwf : P.wf) {x : Int} {y : Nat}
    (hh : RMHaltsWith P (encodeInt x : Int) (y : Int)) :
    HaltsWith (translateSigned P) x (decodeInt y) := by
  apply translate_halts (wrapSigned_wf hwf)
  rcases hh with ⟨regs', ⟨k, hk⟩, hout⟩
  have henc := wrapSigned_encode P x
  have ⟨hcore, hpres⟩ := wrapSigned_core_lift P hk
  have hI0 : regs' (P.maxReg + 1) = 0 := by
    have hp := hpres (P.maxReg + 1) (by omega)
    have hmax : P.maxReg ≠ 0 := by have := P.maxReg_ge_one; omega
    simpa [rmInit, Regs.init, hmax] using hp
  rcases wrapSigned_decode P y regs' hout hI0 with ⟨regs'', hdec, hout''⟩
  exact ⟨regs'', RMSteps.trans henc (RMSteps.trans ⟨k, hcore⟩ hdec), hout''⟩

/-- Forward divergence simulation for native signed integers. -/
theorem translateSigned_diverges {P : RMProg} (hwf : P.wf) {x : Int}
    (hd : RMDiverges P (encodeInt x : Int)) :
    Diverges (translateSigned P) x := by
  apply translate_diverges (wrapSigned_wf hwf)
  have ⟨n0, henc⟩ := wrapSigned_encode P x
  intro N
  rcases hd N with ⟨c', hrm⟩
  have ⟨hcore, _⟩ := wrapSigned_core_lift P hrm
  have hprefix : ∀ (a b : Nat) (c1 c2 : RMConfig),
      RMStepN (wrapSigned P) a c1 c2 → b ≤ a → ∃ c, RMStepN (wrapSigned P) b c1 c := by
    intro a b
    induction b generalizing a with
    | zero => intro c1 _ _ _; exact ⟨c1, .refl c1⟩
    | succ j ih =>
      intro c1 c2 h hle
      cases h with
      | refl _ => omega
      | tail hs hrest =>
        rcases ih _ _ _ hrest (by omega) with ⟨c, hc⟩
        exact ⟨c, .tail hs hc⟩
  exact hprefix (n0 + N) N _ _ (henc.trans hcore) (by omega)

/-- Exact signed halting equivalence when `P` outputs nonnegative integers on natural inputs. -/
theorem translateSigned_halts_iff {P : RMProg} (hwf : P.wf)
    (hnonneg : ∀ (n : Nat) (out : Int), RMHaltsWith P (n : Int) out → 0 ≤ out)
    (x y : Int) :
    HaltsWith (translateSigned P) x y ↔ RMHaltsWith P (encodeInt x : Int) (encodeInt y : Int) := by
  constructor
  · intro hh
    rcases rm_halts_or_diverges hwf (encodeInt x : Int) with ⟨out', hh'⟩ | hd'
    · have hge := hnonneg (encodeInt x) out' hh'
      have hout_eq : (out'.toNat : Int) = out' := Int.toNat_of_nonneg hge
      rw [← hout_eq] at hh'
      have hp := translateSigned_halts hwf hh'
      have hy : y = decodeInt out'.toNat := haltsWith_unique hh hp
      rw [hy, encodeInt_decodeInt]
      exact hh'
    · exfalso
      exact not_halts_and_diverges hh (translateSigned_diverges hwf hd')
  · intro hh
    have hp := translateSigned_halts hwf hh
    rwa [decodeInt_encodeInt] at hp

/-- Exact signed divergence equivalence when `P` outputs nonnegative integers on natural inputs. -/
theorem translateSigned_diverges_iff {P : RMProg} (hwf : P.wf)
    (hnonneg : ∀ (n : Nat) (out : Int), RMHaltsWith P (n : Int) out → 0 ≤ out)
    (x : Int) :
    Diverges (translateSigned P) x ↔ RMDiverges P (encodeInt x : Int) := by
  constructor
  · intro hd
    rcases rm_halts_or_diverges hwf (encodeInt x : Int) with ⟨out', hh'⟩ | hd'
    · exfalso
      have hge := hnonneg (encodeInt x) out' hh'
      have hout_eq : (out'.toNat : Int) = out' := Int.toNat_of_nonneg hge
      rw [← hout_eq] at hh'
      exact not_halts_and_diverges (translateSigned_halts hwf hh') hd
    · exact hd'
  · exact translateSigned_diverges hwf

end Promo.RM
