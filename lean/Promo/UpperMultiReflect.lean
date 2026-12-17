import Lean.Elab.Tactic.Decide
import Lean.AddDecl
import Lean.Elab.Command
import Promo.UpperMultiTree

open Lean Elab Command Meta
open Promo.UpperMulti

namespace Promo.UpperMulti

private def proofType (tree : Expr) : Expr :=
  mkApp3 (.const `Eq [.succ .zero]) (mkConst `Bool)
    (mkApp (mkConst ``SearchTree.passes) tree) (mkConst `Bool.true)

private def recordProof (name : Name) (tree value : Expr) : CommandElabM Expr := do
  liftCoreM <| addDecl (.thmDecl { name, levelParams := [], type := proofType tree, value })
  pure (mkConst name)

private def certifyLeaf (tree : Expr) (name : Name) : CommandElabM Expr := do
  try
    let value ← liftTermElabM <| Term.withDeclName name do
      let goal ← mkFreshExprSyntheticOpaqueMVar (proofType tree)
      let remaining ← Tactic.run goal.mvarId! do
        Tactic.evalTactic (← `(tactic| decide +kernel))
      unless remaining.isEmpty do
        throwError "Incomplete certificate"
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars goal
    recordProof name tree value
  catch e =>
    throwError "While checking {name}: {e.toMessageData}"

private partial def certifySubtree (base : Name) (tree : Expr) (depth index : Nat) :
    CommandElabM (Expr × Nat) := do
  let shape ← liftTermElabM <| withTransparency .all <| whnf tree
  if shape.isAppOf ``SearchTree.leaf && shape.appArg!.isConstOf ``Bool.true then
    return (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true), index)
  if depth = 0 || !shape.isAppOf ``SearchTree.branch then
    let proof ← certifyLeaf shape (base.appendIndexAfter index)
    return (proof, index + 1)
  let (value, next) ← certifyChildren base shape.appArg! (depth - 1) index
  let proof ← recordProof (base.appendIndexAfter next) shape value
  return (proof, next + 1)
where
  certifyChildren (base : Name) (children : Expr) (depth index : Nat) :
      CommandElabM (Expr × Nat) := do
    let shape ← liftTermElabM <| withTransparency .all <| whnf children
    if shape.isAppOf ``List.nil then
      return (mkConst ``SearchTree.passes_branch_nil, index)
    unless shape.isAppOf ``List.cons do
      throwError "Expected a closed list of checks, got {children}"
    let #[_, first, rest] := shape.getAppArgs | throwError "Malformed list of checks"
    let (hfirst, next) ← certifySubtree base first depth index
    let (hrest, next) ← certifyChildren base rest depth next
    return (mkAppN (mkConst ``SearchTree.passes_branch_cons) #[first, rest, hfirst, hrest], next)

/-- Certify a closed finite search in independently checked subtrees. The splitting depth
limits the size of any individual kernel computation. -/
syntax (name := certifyTree) "certify_tree " ident " : " term " using " num : command

@[command_elab certifyTree]
def elabCertifyTree : CommandElab := fun stx => do
  let `(certify_tree $id:ident : $term:term using $depth:num) := stx
    | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ id.getId
  let tree ← liftTermElabM do
    let tree ← Term.elabTermEnsuringType term (mkConst ``SearchTree)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars tree
  let (value, _) ← certifySubtree (name ++ `chunk) tree depth.getNat 0
  let _ ← recordProof name tree value

end Promo.UpperMulti
