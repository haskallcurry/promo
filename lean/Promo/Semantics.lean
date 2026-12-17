import Promo.Syntax

namespace Promo

/-- Unbounded integer tape mapping integer addresses to integer values. -/
abbrev Tape := Int → Int

namespace Tape

def zero : Tape := fun _ => 0

/-- Initial tape: all zeros in iPromo, or `inp` at address 0 in xPromo. -/
def init (xMode : Bool) (inp : Int) : Tape :=
  if xMode then fun a => if a = 0 then inp else 0 else zero

/-- Add `delta` to the cell at address `addr`. -/
def add (t : Tape) (addr : Int) (delta : Int) : Tape :=
  fun a => if a = addr then t a + delta else t a

/-- Set the cell at address `addr` to `val`. -/
def set (t : Tape) (addr : Int) (val : Int) : Tape :=
  fun a => if a = addr then val else t a

@[simp] theorem add_self (t : Tape) (a d : Int) : t.add a d a = t a + d := by
  simp [add]

@[simp] theorem add_other (t : Tape) {a b : Int} (h : b ≠ a) (d : Int) :
    t.add a d b = t b := by
  simp [add, h]

@[simp] theorem set_self (t : Tape) (a v : Int) : t.set a v a = v := by
  simp [set]

@[simp] theorem set_other (t : Tape) {a b : Int} (h : b ≠ a) (v : Int) :
    t.set a v b = t b := by
  simp [set, h]

theorem add_zero_eq (t : Tape) (a : Int) : t.add a 0 = t := by
  funext b
  by_cases h : b = a <;> simp [add, h]

theorem add_add_self (t : Tape) (a d1 d2 : Int) :
    (t.add a d1).add a d2 = t.add a (d1 + d2) := by
  funext b
  by_cases h : b = a <;> simp [add, h, Int.add_assoc]

theorem add_eq_set (t : Tape) (a d : Int) :
    t.add a d = t.set a (t a + d) := by
  funext b
  by_cases h : b = a <;> simp [add, set, h]

theorem set_set_self (t : Tape) (a v1 v2 : Int) :
    (t.set a v1).set a v2 = t.set a v2 := by
  funext b
  by_cases h : b = a <;> simp [set, h]

theorem set_eq_self (t : Tape) (a : Int) :
    t.set a (t a) = t := by
  funext b
  by_cases h : b = a <;> simp [set, h]

theorem add_comm (t : Tape) {a b : Int} (h : a ≠ b) (d1 d2 : Int) :
    (t.add a d1).add b d2 = (t.add b d2).add a d1 := by
  funext c
  by_cases h1 : c = a
  · subst h1; simp [add, h]
  · by_cases h2 : c = b
    · subst h2; simp [add, h1]
    · simp [add, h1, h2]

end Tape

/-- Machine configuration: shared tape, head position, and pending instructions. -/
structure Config where
  tape : Tape
  head : Int
  pending : List Instr

/-- Look up procedure `k` in the procedure table. -/
def getProc? (procs : List Body) (k : Nat) : Option Body :=
  procs[k]?

/-- Exact single-step transition function of Promo v1 (PROMO.md). -/
def step (procs : List Body) (c : Config) : Option Config :=
  match c.pending with
  | [] => none
  | .add d :: rest =>
    some { tape := c.tape.add c.head d, head := c.head, pending := rest }
  | .move d :: rest =>
    some { tape := c.tape, head := c.head + d, pending := rest }
  | .staticCall k :: rest =>
    if c.tape c.head ≠ 0 then
      match getProc? procs k with
      | some body => some { tape := c.tape, head := c.head, pending := body ++ rest }
      | none      => some { tape := c.tape, head := c.head, pending := rest }
    else
      some { tape := c.tape, head := c.head, pending := rest }
  | .dynCall n :: rest =>
    let k := c.tape c.head
    let head' := c.head + (n : Int)
    let ret := Instr.schedMove n :: rest
    if c.tape head' ≠ 0 then
      if 0 ≤ k then
        match getProc? procs k.toNat with
        | some body => some { tape := c.tape, head := head', pending := body ++ ret }
        | none      => some { tape := c.tape, head := head', pending := ret }
      else
        some { tape := c.tape, head := head', pending := ret }
    else
      some { tape := c.tape, head := head', pending := ret }
  | .schedMove n :: rest =>
    some { tape := c.tape, head := c.head - (n : Int), pending := rest }

/-- Initial configuration for a decoded program on integer input `inp`. -/
def initConfig (p : Program) (inp : Int) : Config :=
  { tape := Tape.init p.xMode inp
    head := 0
    pending := (getProc? p.procs 0).getD [] }

/-- Exact `n`-step execution relation. -/
inductive StepN (procs : List Body) : Nat → Config → Config → Prop where
  | refl (c : Config) : StepN procs 0 c c
  | tail {n : Nat} {c1 c2 c3 : Config} :
      step procs c1 = some c2 → StepN procs n c2 c3 → StepN procs (n + 1) c1 c3

/-- Reflexive-transitive closure of `step`. -/
def Steps (procs : List Body) (c1 c2 : Config) : Prop :=
  ∃ n, StepN procs n c1 c2

namespace StepN

theorem single {procs : List Body} {c1 c2 : Config} (h : step procs c1 = some c2) :
    StepN procs 1 c1 c2 :=
  .tail h (.refl c2)

theorem trans {procs : List Body} {n m : Nat} {c1 c2 c3 : Config}
    (h1 : StepN procs n c1 c2) (h2 : StepN procs m c2 c3) :
    StepN procs (n + m) c1 c3 := by
  induction h1 with
  | refl _ =>
    simpa [Nat.zero_add] using h2
  | tail hstep _ ih =>
    have := StepN.tail hstep (ih h2)
    simpa [Nat.add_right_comm, Nat.add_assoc] using this

theorem deterministic {procs : List Body} {n : Nat} {c c1 c2 : Config}
    (h1 : StepN procs n c c1) (h2 : StepN procs n c c2) : c1 = c2 := by
  induction h1 generalizing c2 with
  | refl _ =>
    cases h2; rfl
  | tail hs1 _ ih =>
    cases h2 with
    | tail hs2 h2' =>
      rw [hs1] at hs2
      injection hs2 with eq
      subst eq
      exact ih h2'

/-- Prefix framing for a single step: appending `suffix` to pending instructions commutes with `step`. -/
theorem step_append {procs : List Body} {t t' : Tape} {h h' : Int}
    {p p' suffix : List Instr}
    (hs : step procs ⟨t, h, p⟩ = some ⟨t', h', p'⟩) :
    step procs ⟨t, h, p ++ suffix⟩ = some ⟨t', h', p' ++ suffix⟩ := by
  cases p with
  | nil => simp [step] at hs
  | cons ins rest =>
    cases ins with
    | add d =>
      simp [step] at hs ⊢
      rcases hs with ⟨rfl, rfl, rfl⟩
      trivial
    | move d =>
      simp [step] at hs ⊢
      rcases hs with ⟨rfl, rfl, rfl⟩
      trivial
    | staticCall k =>
      simp only [step, List.cons_append] at hs ⊢
      by_cases hnz : t h = 0
      · simp [hnz] at hs ⊢
        rcases hs with ⟨rfl, rfl, rfl⟩
        trivial
      · simp [hnz] at hs ⊢
        cases hget : getProc? procs k with
        | none =>
          simp [hget] at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl⟩
          trivial
        | some body =>
          simp [hget] at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl⟩
          simp [List.append_assoc]
    | dynCall n =>
      simp only [step, List.cons_append] at hs ⊢
      by_cases hnz : t (h + ↑n) = 0
      · simp [hnz] at hs ⊢
        rcases hs with ⟨rfl, rfl, rfl⟩
        trivial
      · simp [hnz] at hs ⊢
        by_cases hge : 0 ≤ t h
        · simp [hge] at hs ⊢
          cases hget : getProc? procs (t h).toNat with
          | none =>
            simp [hget] at hs ⊢
            rcases hs with ⟨rfl, rfl, rfl⟩
            trivial
          | some body =>
            simp [hget] at hs ⊢
            rcases hs with ⟨rfl, rfl, rfl⟩
            simp [List.append_assoc]
        · simp [hge] at hs ⊢
          rcases hs with ⟨rfl, rfl, rfl⟩
          trivial
    | schedMove n =>
      simp [step] at hs ⊢
      rcases hs with ⟨rfl, rfl, rfl⟩
      trivial

/-- Framing lemma: any `n`-step execution from `p` to `p'` lifts to `p ++ suffix` to `p' ++ suffix`. -/
theorem frame {procs : List Body} {n : Nat} {t t' : Tape} {h h' : Int}
    {p p' : List Instr} (suffix : List Instr)
    (hrun : StepN procs n ⟨t, h, p⟩ ⟨t', h', p'⟩) :
    StepN procs n ⟨t, h, p ++ suffix⟩ ⟨t', h', p' ++ suffix⟩ := by
  generalize hc1 : (⟨t, h, p⟩ : Config) = c1 at hrun
  generalize hc2 : (⟨t', h', p'⟩ : Config) = c2 at hrun
  induction hrun generalizing t h p t' h' p' with
  | refl c =>
    subst hc1
    injection hc2 with e1 e2 e3
    subst e1; subst e2; subst e3
    exact .refl _
  | @tail m c1 c2 c3 hs hrest ih =>
    subst hc1
    cases c2 with
    | mk t2 h2 p2 =>
      exact .tail (step_append hs) (ih rfl hc2)

theorem halting_step_none {procs : List Body} {c : Config} (hp : c.pending = []) :
    step procs c = none := by
  cases c with
  | mk t h p =>
    simp at hp
    subst hp
    rfl

theorem halted_unique_steps {procs : List Body} {n m : Nat} {c c1 c2 : Config}
    (h1 : StepN procs n c c1) (hp1 : c1.pending = [])
    (h2 : StepN procs m c c2) (hp2 : c2.pending = []) :
    n = m ∧ c1 = c2 := by
  induction h1 generalizing m with
  | refl _ =>
    cases h2 with
    | refl _ => exact ⟨rfl, rfl⟩
    | tail hs _ =>
      rw [halting_step_none hp1] at hs
      contradiction
  | tail hs1 h1' ih =>
    cases h2 with
    | refl _ =>
      rw [halting_step_none hp2] at hs1
      contradiction
    | tail hs2 h2' =>
      rw [hs1] at hs2
      injection hs2 with eq
      subst eq
      have ⟨hnm, hc⟩ := ih hp1 h2'
      exact ⟨congrArg (· + 1) hnm, hc⟩

end StepN

namespace Steps

theorem refl (procs : List Body) (c : Config) : Steps procs c c :=
  ⟨0, .refl c⟩

theorem single {procs : List Body} {c1 c2 : Config} (h : step procs c1 = some c2) :
    Steps procs c1 c2 :=
  ⟨1, .single h⟩

theorem trans {procs : List Body} {c1 c2 c3 : Config}
    (h1 : Steps procs c1 c2) (h2 : Steps procs c2 c3) :
    Steps procs c1 c3 := by
  rcases h1 with ⟨n, hn⟩
  rcases h2 with ⟨m, hm⟩
  exact ⟨n + m, hn.trans hm⟩

theorem frame {procs : List Body} {t t' : Tape} {h h' : Int}
    {p p' : List Instr} (suffix : List Instr)
    (hrun : Steps procs ⟨t, h, p⟩ ⟨t', h', p'⟩) :
    Steps procs ⟨t, h, p ++ suffix⟩ ⟨t', h', p' ++ suffix⟩ := by
  rcases hrun with ⟨n, hn⟩
  exact ⟨n, hn.frame suffix⟩

theorem frame_nil {procs : List Body} {t t' : Tape} {h h' : Int}
    {p : List Instr} (suffix : List Instr)
    (hrun : Steps procs ⟨t, h, p⟩ ⟨t', h', []⟩) :
    Steps procs ⟨t, h, p ++ suffix⟩ ⟨t', h', suffix⟩ := by
  simpa using frame suffix hrun

end Steps

/-- A program halts on input `inp` with output `out` (the cell under the final head). -/
def HaltsWith (src : String) (inp : Int) (out : Int) : Prop :=
  let p := decode src
  ∃ c : Config, Steps p.procs (initConfig p inp) c ∧ c.pending = [] ∧ c.tape c.head = out

/-- A program diverges on input `inp`: it can take arbitrarily many steps. -/
def Diverges (src : String) (inp : Int) : Prop :=
  let p := decode src
  ∀ n : Nat, ∃ c : Config, StepN p.procs n (initConfig p inp) c

theorem haltsWith_unique {src : String} {inp out1 out2 : Int}
    (h1 : HaltsWith src inp out1) (h2 : HaltsWith src inp out2) : out1 = out2 := by
  rcases h1 with ⟨c1, ⟨n1, hn1⟩, hp1, ho1⟩
  rcases h2 with ⟨c2, ⟨n2, hn2⟩, hp2, ho2⟩
  have ⟨_, hc⟩ := StepN.halted_unique_steps hn1 hp1 hn2 hp2
  subst hc
  rw [← ho1, ← ho2]

theorem not_halts_and_diverges {src : String} {inp out : Int}
    (hh : HaltsWith src inp out) (hd : Diverges src inp) : False := by
  rcases hh with ⟨c1, ⟨n, hn⟩, hp1, _⟩
  rcases hd (n + 1) with ⟨c2, hn1⟩
  have split : ∀ (k : Nat) (a b : Config), StepN (decode src).procs (k + 1) a b →
      ∃ c_mid, StepN (decode src).procs k a c_mid ∧ (step (decode src).procs c_mid).isSome := by
    intro k
    induction k with
    | zero =>
      intro a b h
      cases h with
      | tail hs _ => exact ⟨a, .refl a, by simp [hs]⟩
    | succ k ih =>
      intro a b h
      cases h with
      | tail hs hrest =>
        rcases ih _ _ hrest with ⟨cm, hcm, hsome⟩
        exact ⟨cm, .tail hs hcm, hsome⟩
  rcases split n _ _ hn1 with ⟨cm, hcm, hsome⟩
  have heq := StepN.deterministic hn hcm
  subst heq
  rw [StepN.halting_step_none hp1] at hsome
  simp at hsome

/-- Exact iPromo witness: an iPromo word of exact length `n` that halts with output `z`. -/
def ExactWitness (n : Nat) (z : Int) : Prop :=
  ∃ src : String, isIPromo src = true ∧ progLen src = n ∧ HaltsWith src 0 z

/-- Busy Beaver lower bound `iBB(n) ≥ z`: some length-`n` halting iPromo word outputs at least `z`. -/
def IBBGe (n : Nat) (z : Int) : Prop :=
  ∃ out : Int, z ≤ out ∧ ExactWitness n out

/-- Kolmogorov complexity upper bound `Kᵢ(z) ≤ n`: some iPromo word of length at most `n` outputs `z`. -/
def KiLe (z : Int) (n : Nat) : Prop :=
  ∃ src : String, isIPromo src = true ∧ progLen src ≤ n ∧ HaltsWith src 0 z

theorem ExactWitness.toIBBGe {n : Nat} {z : Int} (h : ExactWitness n z) : IBBGe n z :=
  ⟨z, Int.le_refl z, h⟩

theorem ExactWitness.toIBBGe_of_le {n : Nat} {z out : Int}
    (hle : z ≤ out) (h : ExactWitness n out) : IBBGe n z :=
  ⟨out, hle, h⟩

theorem ExactWitness.toKiLe {n : Nat} {z : Int} (h : ExactWitness n z) : KiLe z n := by
  rcases h with ⟨src, hi, hl, hh⟩
  exact ⟨src, hi, hl ▸ Nat.le_refl n, hh⟩

end Promo
