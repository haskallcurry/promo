import Promo.Syntax
import Promo.Semantics

namespace Promo

/-!
# Executable Sparse-Tape Evaluator for Promo v1

Provides an executable step-bounded evaluator (with sparse association-list tape)
suitable for running Promo programs from the Lean CLI (`promo-lean`) and testing
conformance against `promo.py`.
-/

abbrev SparseTape := List (Int × Int)

namespace SparseTape

def get (t : SparseTape) (a : Int) : Int :=
  match t.find? (fun p => p.1 == a) with
  | some (_, v) => v
  | none => 0

def set (t : SparseTape) (a v : Int) : SparseTape :=
  let rest := t.filter (fun p => p.1 != a)
  if v == 0 then rest else (a, v) :: rest

def add (t : SparseTape) (a d : Int) : SparseTape :=
  set t a (get t a + d)

def init (xMode : Bool) (inp : Int) : SparseTape :=
  if xMode && inp != 0 then [(0, inp)] else []

end SparseTape

inductive EvalStatus where
  | halted (output : Int) (steps : Nat) (head : Int)
  | pending (steps : Nat) (head : Int)
  deriving Repr, DecidableEq

/-- Execute a decoded Promo program up to `limit` small steps. -/
def runSmallStep (p : Program) (inp : Int) (limit : Nat) : EvalStatus :=
  let initTape := SparseTape.init p.xMode inp
  let initPending := (getProc? p.procs 0).getD []
  go limit 0 initTape 0 initPending
where
  go : Nat → Nat → SparseTape → Int → List Instr → EvalStatus
    | _, steps, tape, head, [] =>
      .halted (SparseTape.get tape head) steps head
    | 0, steps, _, head, _ :: _ =>
      .pending steps head
    | fuel + 1, steps, tape, head, ins :: rest =>
      match ins with
      | .add d =>
        go fuel (steps + 1) (SparseTape.add tape head d) head rest
      | .move d =>
        go fuel (steps + 1) tape (head + d) rest
      | .staticCall k =>
        if SparseTape.get tape head != 0 then
          match getProc? p.procs k with
          | some body => go fuel (steps + 1) tape head (body ++ rest)
          | none      => go fuel (steps + 1) tape head rest
        else
          go fuel (steps + 1) tape head rest
      | .dynCall n =>
        let k := SparseTape.get tape head
        let head' := head + (n : Int)
        let ret := Instr.schedMove n :: rest
        if SparseTape.get tape head' != 0 && k >= 0 then
          match getProc? p.procs k.toNat with
          | some body => go fuel (steps + 1) tape head' (body ++ ret)
          | none      => go fuel (steps + 1) tape head' ret
        else
          go fuel (steps + 1) tape head' ret
      | .schedMove n =>
        go fuel (steps + 1) tape (head - (n : Int)) rest

/-! ## Soundness of `runSmallStep` with respect to `Promo.Semantics` -/

namespace SparseTape

def toTape (t : SparseTape) : Tape := fun a => get t a

private theorem find?_filter_self (t : SparseTape) (a : Int) :
    (t.filter (fun p => p.1 != a)).find? (fun p => p.1 == a) = none := by
  induction t with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p.1 = a
    · subst h; simp [ih]
    · have hne : (p.1 != a) = true := by simp [h]
      have hbeq : (p.1 == a) = false := by simp [h]
      simp [hne, hbeq, ih]

private theorem find?_filter_ne (t : SparseTape) {a b : Int} (hab : b ≠ a) :
    (t.filter (fun p => p.1 != a)).find? (fun p => p.1 == b) = t.find? (fun p => p.1 == b) := by
  induction t with
  | nil => rfl
  | cons p rest ih =>
    by_cases hpa : p.1 = a
    · have h1 : (p.1 != a) = false := by simp [hpa]
      have h2 : (p.1 == b) = false := by simp [hpa, hab.symm]
      simp [h1, h2, ih]
    · have h1 : (p.1 != a) = true := by simp [hpa]
      by_cases hpb : p.1 = b
      · have h2 : (p.1 == b) = true := by simp [hpb]
        simp [h1, h2]
      · have h2 : (p.1 == b) = false := by simp [hpb]
        simp [h1, h2, ih]

theorem get_set (t : SparseTape) (a v b : Int) :
    get (set t a v) b = if b = a then v else get t b := by
  unfold set get
  by_cases hba : b = a
  · subst hba
    by_cases hv : v = 0
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [find?_filter_self]
    · have hvb : (v == 0) = false := by simp [hv]
      simp [hvb]
  · by_cases hv : v = 0
    · subst hv; simp [hba, find?_filter_ne t hba]
    · have hvb : (v == 0) = false := by simp [hv]
      have hne : (a == b) = false := by simp [Ne.symm hba]
      simp [hvb, hne, hba, find?_filter_ne t hba]

theorem toTape_add (t : SparseTape) (a d : Int) :
    toTape (add t a d) = Tape.add (toTape t) a d := by
  funext b
  unfold toTape add Tape.add
  by_cases h : b = a <;> simp [get_set, h]

theorem toTape_init (xMode : Bool) (inp : Int) :
    toTape (init xMode inp) = Tape.init xMode inp := by
  funext b
  unfold toTape init Tape.init get
  cases xMode with
  | false => simp [Tape.zero]
  | true =>
    by_cases hinp : inp = 0
    · subst hinp; simp
    · have h1 : (inp != 0) = true := by simp [hinp]
      by_cases hb : b = 0
      · subst hb; simp [h1]
      · have h2 : ((0 : Int) == b) = false := by simp [Ne.symm hb]
        simp [h1, h2, hb]

end SparseTape

private theorem runSmallStep_go_sound (p : Program) :
    ∀ (fuel steps : Nat) (st : SparseTape) (head : Int) (pending : List Instr)
      (out : Int) (totalSteps : Nat) (finalHead : Int),
      runSmallStep.go p fuel steps st head pending = .halted out totalSteps finalHead →
      ∃ c' : Config, Steps p.procs ⟨st.toTape, head, pending⟩ c' ∧
        c'.pending = [] ∧ c'.tape c'.head = out ∧ c'.head = finalHead := by
  intro fuel
  induction fuel with
  | zero =>
    intro steps st head pending out totalSteps finalHead hrun
    cases pending with
    | nil =>
      simp [runSmallStep.go] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨st.toTape, head, []⟩, ⟨0, .refl _⟩, rfl, rfl, rfl⟩
    | cons ins rest =>
      simp [runSmallStep.go] at hrun
  | succ fuel ih =>
    intro steps st head pending out totalSteps finalHead hrun
    cases pending with
    | nil =>
      simp [runSmallStep.go] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨st.toTape, head, []⟩, ⟨0, .refl _⟩, rfl, rfl, rfl⟩
    | cons ins rest =>
      cases ins with
      | add d =>
        simp only [runSmallStep.go] at hrun
        rcases ih (steps + 1) (st.add head d) head rest out totalSteps finalHead hrun with
          ⟨c', ⟨k, hk⟩, hpend, hout, hhead⟩
        rw [SparseTape.toTape_add] at hk
        exact ⟨c', ⟨k + 1, .tail (by simp [step]) hk⟩, hpend, hout, hhead⟩
      | move d =>
        simp only [runSmallStep.go] at hrun
        rcases ih (steps + 1) st (head + d) rest out totalSteps finalHead hrun with
          ⟨c', ⟨k, hk⟩, hpend, hout, hhead⟩
        exact ⟨c', ⟨k + 1, .tail (by simp [step]) hk⟩, hpend, hout, hhead⟩
      | staticCall k =>
        simp only [runSmallStep.go] at hrun
        by_cases hnz : st.get head = 0
        · have hb : (st.get head != 0) = false := by simp [hnz]
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
          rcases ih (steps + 1) st head rest out totalSteps finalHead hrun with
            ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
          have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest⟩ =
              some ⟨st.toTape, head, rest⟩ := by
            simp [step, SparseTape.toTape, hnz]
          exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
        · have hb : (st.get head != 0) = true := by simp [hnz]
          simp only [hb, ↓reduceIte] at hrun
          cases hget : getProc? p.procs k with
          | none =>
            rw [hget] at hrun
            rcases ih (steps + 1) st head rest out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest⟩ =
                some ⟨st.toTape, head, rest⟩ := by
              simp [step, SparseTape.toTape, hnz, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
          | some body =>
            rw [hget] at hrun
            rcases ih (steps + 1) st head (body ++ rest) out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .staticCall k :: rest⟩ =
                some ⟨st.toTape, head, body ++ rest⟩ := by
              simp [step, SparseTape.toTape, hnz, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
      | dynCall n =>
        simp only [runSmallStep.go] at hrun
        by_cases hcond : st.get (head + (n : Int)) ≠ 0 ∧ 0 ≤ st.get head
        · have hb : ((st.get (head + (n : Int)) != 0) && decide (st.get head ≥ 0)) = true := by
            simp [hcond.1, hcond.2]
          simp only [hb, ↓reduceIte] at hrun
          cases hget : getProc? p.procs (st.get head).toNat with
          | none =>
            rw [hget] at hrun
            rcases ih (steps + 1) st (head + (n : Int)) (.schedMove n :: rest) out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .dynCall n :: rest⟩ =
                some ⟨st.toTape, head + (n : Int), .schedMove n :: rest⟩ := by
              simp [step, SparseTape.toTape, hcond.1, hcond.2, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
          | some body =>
            rw [hget] at hrun
            rcases ih (steps + 1) st (head + (n : Int)) (body ++ .schedMove n :: rest) out totalSteps finalHead hrun with
              ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
            have hstep : step p.procs ⟨st.toTape, head, .dynCall n :: rest⟩ =
                some ⟨st.toTape, head + (n : Int), body ++ .schedMove n :: rest⟩ := by
              simp [step, SparseTape.toTape, hcond.1, hcond.2, hget]
            exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
        · have hb : ((st.get (head + (n : Int)) != 0) && decide (st.get head ≥ 0)) = false := by
            by_cases h1 : st.get (head + (n : Int)) = 0
            · simp [h1]
            · have h2 : ¬ (0 ≤ st.get head) := fun h => hcond ⟨h1, h⟩
              have h2' : ¬ (st.get head ≥ 0) := by omega
              simp [h2']
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
          rcases ih (steps + 1) st (head + (n : Int)) (.schedMove n :: rest) out totalSteps finalHead hrun with
            ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
          have hstep : step p.procs ⟨st.toTape, head, .dynCall n :: rest⟩ =
              some ⟨st.toTape, head + (n : Int), .schedMove n :: rest⟩ := by
            by_cases h1 : st.get (head + (n : Int)) = 0
            · simp [step, SparseTape.toTape, h1]
            · have h2 : ¬ (0 ≤ st.get head) := fun h => hcond ⟨h1, h⟩
              simp [step, SparseTape.toTape, h1, h2]
          exact ⟨c', ⟨m + 1, .tail hstep hm⟩, hpend, hout, hhead⟩
      | schedMove n =>
        simp only [runSmallStep.go] at hrun
        rcases ih (steps + 1) st (head - (n : Int)) rest out totalSteps finalHead hrun with
          ⟨c', ⟨m, hm⟩, hpend, hout, hhead⟩
        exact ⟨c', ⟨m + 1, .tail (by simp [step]) hm⟩, hpend, hout, hhead⟩

/-- Soundness of the executable evaluator: if `runSmallStep (decode src)` halts with `out`,
    then `src` semantically halts with `out` on `inp`. -/
theorem runSmallStep_sound {src : String} {inp out : Int} {limit steps : Nat} {finalHead : Int}
    (h : runSmallStep (decode src) inp limit = .halted out steps finalHead) :
    HaltsWith src inp out := by
  unfold runSmallStep at h
  rcases runSmallStep_go_sound (decode src) limit 0 (SparseTape.init (decode src).xMode inp) 0
    ((getProc? (decode src).procs 0).getD []) out steps finalHead h with ⟨c', hsteps, hpend, hout, _⟩
  rw [SparseTape.toTape_init] at hsteps
  exact ⟨c', hsteps, hpend, hout⟩

end Promo
