import Promo.UpperSearch.Words

namespace Promo.UpperSearch

open UpperMulti (SearchTree)

private def frontier : Nat → SearchTree → List SearchTree
  | 0, tree => [tree]
  | _ + 1, .leaf true => []
  | _ + 1, .leaf false => [.leaf false]
  | depth + 1, .branch trees => trees.flatMap (frontier depth)

private theorem all_frontier (depth : Nat) (tree : SearchTree) :
    (frontier depth tree).all (·.passes) = tree.passes := by
  induction depth generalizing tree with
  | zero => simp [frontier]
  | succ depth ih =>
    cases tree with
    | leaf ok => cases ok <;> rfl
    | branch trees =>
      simp only [frontier, List.all_flatMap, SearchTree.passes_branch, ih]

def sliceCount (budget : Nat) (bound : Int) (except : List Body) (depth : Nat)
    (quick : BodyCheck := .none) (both : Bool := false) : Nat :=
  (frontier depth (singleProcedureTree budget bound except quick both)).length

def singleProcedureSlice (budget : Nat) (bound : Int) (except : List Body)
    (depth start count : Nat) (quick : BodyCheck := .none) (both : Bool := false) : SearchTree :=
  .branch (((frontier depth (singleProcedureTree budget bound except quick both)).drop start).take count)

theorem singleProcedureSlice_append {budget : Nat} {bound : Int} {except : List Body}
    {depth start left right : Nat} {quick : BodyCheck} {both : Bool}
    (hl : (singleProcedureSlice budget bound except depth start left quick both).passes = true)
    (hr : (singleProcedureSlice budget bound except depth (start + left) right quick both).passes = true) :
    (singleProcedureSlice budget bound except depth start (left + right) quick both).passes = true := by
  simp only [singleProcedureSlice, SearchTree.passes_branch, List.take_add, List.all_append,
    List.drop_drop, Bool.and_eq_true] at *
  exact ⟨hl, hr⟩

theorem checkSingleProcedure_of_slices {budget : Nat} {bound : Int} {except : List Body}
    {depth count : Nat} {quick : BodyCheck} {both : Bool}
    (hlen : sliceCount budget bound except depth quick both ≤ count)
    (h : (singleProcedureSlice budget bound except depth 0 count quick both).passes = true) :
    checkSingleProcedure budget bound except quick both = true := by
  apply checkSingleProcedure_of_tree
  simpa only [singleProcedureSlice, SearchTree.passes_branch, List.drop_zero,
    List.take_of_length_le hlen, all_frontier] using h

end Promo.UpperSearch
