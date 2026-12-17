import Promo.UpperSearch.Sign
import Promo.UpperSearch.Word

namespace Promo.UpperSearch

/-- Reverse an arithmetic atom's sign. -/
def Atom.flipSign : Atom → Atom
  | .plus => .minus
  | .minus => .plus
  | i => i

@[simp] theorem Atom.instr_flipSign (i : Atom) :
    i.flipSign.instr = flipSignInstr i.instr := by
  cases i <;> rfl

@[simp] theorem Atom.cost_flipSign (i : Atom) : i.flipSign.cost = i.cost := by
  cases i <;> rfl

@[simp] theorem Atom.gap_flipSign (prev : Option Atom) (i : Atom) :
    i.flipSign.gap (prev.map Atom.flipSign) = i.gap prev := by
  cases prev with
  | none => cases i <;> rfl
  | some p => cases p <;> cases i <;> rfl

@[simp] theorem Atom.cancel_flipSign (prev : Option Atom) (i : Atom) :
    i.flipSign.cancel (prev.map Atom.flipSign) = i.cancel prev := by
  cases prev with
  | none => cases i <;> rfl
  | some p => cases p <;> cases i <;> rfl

/-- Flip the arithmetic signs throughout a reduced word. -/
def Word.flipSign (w : Word) : Word := w.map Atom.flipSign

@[simp] theorem Word.flipSign_nil : Word.flipSign [] = [] := rfl

@[simp] theorem Word.flipSign_cons (i : Atom) (w : Word) :
    Word.flipSign (i :: w) = i.flipSign :: w.flipSign := rfl

@[simp] theorem Word.body_flipSign (w : Word) : w.flipSign.body = UpperSearch.flipSign w.body := by
  induction w with
  | nil => rfl
  | cons i rest ih =>
    change i.flipSign.instr :: Word.body (Word.flipSign rest) = UpperSearch.flipSign (i.instr :: Word.body rest)
    simp [ih]

@[simp] theorem Word.cost_flipSign (w : Word) : w.flipSign.cost = w.cost := by
  induction w with
  | nil => rfl
  | cons i rest ih =>
    change i.flipSign.cost + Word.cost (Word.flipSign rest) = i.cost + Word.cost rest
    simp [ih]

@[simp] theorem Word.costFrom_flipSign (w : Word) (prev : Option Atom) :
    w.flipSign.costFrom (prev.map Atom.flipSign) = w.costFrom prev := by
  induction w generalizing prev with
  | nil => rfl
  | cons i rest ih =>
    have ht := ih (some i)
    change Word.costFrom (some i.flipSign) (Word.flipSign rest) = Word.costFrom (some i) rest at ht
    simp [Word.costFrom, ht]

private theorem allAdjacent_cons_cons {r : α → α → Prop} (a b : α) (l : List α) :
    allAdjacent r (a :: b :: l) ↔ r a b ∧ allAdjacent r (b :: l) := by
  simp [allAdjacent]

@[simp] theorem Word.reduced_flipSign (w : Word) : w.flipSign.reduced ↔ w.reduced := by
  induction w with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil => simp [Word.flipSign, Word.reduced, allAdjacent]
    | cons j rest =>
      let rel := fun a b : Atom => b.cancel (some a) = false
      change allAdjacent rel (i.flipSign :: j.flipSign :: Word.flipSign rest) ↔ allAdjacent rel (i :: j :: rest)
      rw [allAdjacent_cons_cons, allAdjacent_cons_cons]
      have hc : rel i.flipSign j.flipSign = rel i j := by
        change (j.flipSign.cancel ((some i).map Atom.flipSign) = false) = (j.cancel (some i) = false)
        rw [Atom.cancel_flipSign]
      rw [hc]
      exact and_congr_right (fun _ => ih)

def Atom.isArithmetic : Atom → Bool
  | .plus | .minus => true
  | _ => false

def Word.hasArithmetic (w : Word) : Bool := w.any Atom.isArithmetic

/-- The first arithmetic atom is positive, or there are no arithmetic atoms. -/
def Word.positiveFirst : Word → Bool
  | [] => true
  | .plus :: _ => true
  | .minus :: _ => false
  | _ :: rest => Word.positiveFirst rest

/-- Adding a minus to a canonical prefix requires an earlier arithmetic atom.
The search stores that prefix in reverse order. -/
def Atom.signAllowed (i : Atom) (rev : Word) : Bool :=
  i != .minus || rev.hasArithmetic

@[simp] theorem Word.hasArithmetic_reverse (w : Word) : Word.hasArithmetic w.reverse = w.hasArithmetic := by
  apply Bool.eq_iff_iff.mpr
  simp [Word.hasArithmetic, List.any_eq_true]

/-- Appending a suffix can only decide the first sign if the prefix has no arithmetic. -/
theorem Word.positiveFirst_append (pre rest : Word) :
    Word.positiveFirst (pre ++ rest) = (pre.positiveFirst && (pre.hasArithmetic || rest.positiveFirst)) := by
  induction pre with
  | nil => simp [Word.positiveFirst, Word.hasArithmetic]
  | cons i pre ih => cases i <;> simp [Word.positiveFirst, Word.hasArithmetic, Atom.isArithmetic] at ih ⊢ <;> exact ih

theorem Word.positiveFirst_prefix {pre rest : Word} (h : Word.positiveFirst (pre ++ rest) = true) :
    pre.positiveFirst = true := by
  rw [Word.positiveFirst_append, Bool.and_eq_true] at h
  exact h.1

/-- A canonical word cannot choose a minus before its first arithmetic atom. -/
theorem Word.positiveFirst_next {rev rest : Word} {i : Atom}
    (h : Word.positiveFirst (rev.reverse ++ i :: rest) = true) : i.signAllowed rev = true := by
  cases i <;> simp [Atom.signAllowed]
  rw [Word.positiveFirst_append, Bool.and_eq_true] at h
  simpa [Word.positiveFirst] using h.2

/-- Every noncanonical word becomes canonical by reversing its arithmetic signs. -/
theorem Word.positiveFirst_flipSign {w : Word} (h : w.positiveFirst = false) :
    w.flipSign.positiveFirst = true := by
  induction w with
  | nil => simp [Word.positiveFirst] at h
  | cons i rest ih =>
    cases i <;> simp [Word.positiveFirst, Atom.flipSign] at h ⊢
    all_goals exact ih h

end Promo.UpperSearch
