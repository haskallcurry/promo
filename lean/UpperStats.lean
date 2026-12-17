import Promo.UpperMultiCancelSearch
import Promo.UpperMultiTenChecks
import Lean.PrivateName
import Promo.UpperSearch.Fast

/-!
Optional diagnostics for the singleton and multi-procedure searches. From
`lean/`, build `Promo.UpperSearch.Fast`, `Promo.UpperMultiCancelSearch`,
and `Promo.UpperMultiTenChecks`, then run `lake env lean UpperStats.lean`.
The counters use Lean's executable evaluator. The upper-bound theorems use
separate kernel-checked certificates.
-/

namespace Promo.UpperStats

open UpperSearch

-- Reuse private implementation details without exporting a diagnostic API.
macro "words_private% " name:ident : term => do
  let name := `Promo.UpperSearch ++ name.getId
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Promo.UpperSearch.Words name))

private abbrev Flat := words_private% Flat

private structure Counts where
  nodes : Nat
  flatCuts : Nat
  prefixCuts : Nat
  oneCallBounds : Nat
  geometryBounds : Nat
  executionChecks : Nat
  deriving Repr

private def Counts.add (a b : Counts) : Counts :=
  ⟨a.nodes + b.nodes, a.flatCuts + b.flatCuts, a.prefixCuts + b.prefixCuts,
    a.oneCallBounds + b.oneCallBounds, a.geometryBounds + b.geometryBounds,
    a.executionChecks + b.executionChecks⟩

private def leafCounts (bound : Nat) (rev : Word) (flat : Option Flat) : Counts :=
  if flat.isSome then ⟨1, 0, 0, 0, 0, 0⟩ else
    let b := Word.body rev.reverse
    if geometryOrNonpositive.accepts true (bound : Int) b then
      if UpperSingleCall.checkOneDynamic b &&
          decide (UpperSingleCall.oneDynamicBound (bodySourceCost b) ≤ bound) then
        ⟨1, 0, 0, 1, 0, 0⟩
      else ⟨1, 0, 0, 0, 1, 0⟩
    else ⟨1, 0, 0, 0, 0, 1⟩

private def count (bound : Nat) : Nat → Nat → Word → Option Flat → Counts
  | 0, _, rev, flat | _ + 1, 0, rev, flat => leafCounts bound rev flat
  | fuel + 1, budget + 1, rev, flat =>
    if (words_private% flatEnds) (budget + 1) flat then ⟨1, 1, 0, 0, 0, 0⟩ else
      ((words_private% choices) (budget + 1)).foldl (fun acc i =>
        let cost := i.cost + Atom.gap rev.head? i
        if cost ≤ budget + 1 ∧ i.cancel rev.head? = false ∧ i.signAllowed rev = true then
          let next := flat.bind fun f => (words_private% Flat.advance) f i
          if (words_private% cutPrefix) (budget + 1 - cost) (i :: rev) flat next then
            acc.add ⟨1, 0, 1, 0, 0, 0⟩
          else acc.add (count bound fuel (budget + 1 - cost) (i :: rev) next)
        else acc)
        (leafCounts bound rev flat)

#eval [7, 8, 9, 10].map fun n =>
  (n, count (if n = 10 then 11 else n) n n [] (some (words_private% Flat.start)))

section Multi

open UpperMulti

private structure MultiCounts where
  calledTables : Nat
  afterCancellation : Nat
  executionChecks : Nat
  deriving Repr

private def countUnchecked : SearchTree → Nat
  | .leaf ok => if ok then 0 else 1
  | .branch branches => (branches.map countUnchecked).sum

private def countMulti (extraProcedures budget : Nat) : MultiCounts :=
  let called := ((List.range (budget + 1)).map fun total =>
    countUnchecked (eachCalledTableTree extraProcedures total (fun _ => false))).sum
  let reduced := countUnchecked (cancelledTailTree extraProcedures budget (fun _ => false))
  let execution := countUnchecked (cancelledTailTree extraProcedures budget fun p =>
    (p.drop 1).all (quietBody 0 0) || checkNonpositive p || checkFlat 10 p ||
      checkDrift 12 p || checkTrail p || checkSix p || checkMultiplier p || checkMultiplierWalk p)
  ⟨called, reduced, execution⟩

#eval [1, 2, 3, 4].map fun extraProcedures =>
  (extraProcedures + 1, countMulti extraProcedures (10 - 2 * extraProcedures))

end Multi

end Promo.UpperStats
