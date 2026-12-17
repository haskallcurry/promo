import Promo.Syntax

namespace Promo.UpperSearch

/-- Instructions remaining after erasing unavailable static calls.
    A dynamic call stores one less than its positive offset. -/
inductive Atom where
  | plus | minus | left | right
  | dynCall (offsetPred : Nat)
  deriving DecidableEq, Repr

def Atom.instr : Atom → Instr
  | .plus => .add 1
  | .minus => .add (-1)
  | .left => .move (-1)
  | .right => .move 1
  | .dynCall k => .dynCall (k + 1)

def Atom.cost : Atom → Nat
  | .dynCall k => k + 1
  | _ => 1

abbrev Word := List Atom

def Word.body (w : Word) : Body :=
  w.map Atom.instr

def Word.cost (w : Word) : Nat :=
  (w.map Atom.cost).sum

/-- Adjacent dynamic calls must be separated by a cancelled pair. -/
def Atom.gap : Option Atom → Atom → Nat
  | some (.dynCall _), .dynCall _ => 2
  | _, _ => 0

def Word.costFrom (prev : Option Atom) : Word → Nat
  | [] => 0
  | i :: rest => i.cost + i.gap prev + Word.costFrom (some i) rest

def Atom.cancel (prev : Option Atom) : Atom → Bool
  | .plus => prev == some .minus
  | .minus => prev == some .plus
  | .left => prev == some .right
  | .right => prev == some .left
  | .dynCall _ => false

def Word.reduced (w : Word) : Prop :=
  allAdjacent (fun a b : Atom => b.cancel (some a) = false) w

end Promo.UpperSearch
