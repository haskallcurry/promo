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

end Promo
