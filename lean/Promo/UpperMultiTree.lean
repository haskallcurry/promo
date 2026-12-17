
namespace Promo.UpperMulti

/-- A finite collection of computations that can be checked in separate kernel declarations. -/
inductive SearchTree where
  | leaf (pass : Bool)
  | branch (cases : List SearchTree)
  deriving Inhabited

noncomputable def SearchTree.passes : SearchTree → Bool :=
  @SearchTree.rec (fun _ => Bool) (fun _ => Bool) id (fun _ h => h) true
    (fun _ _ h t => h && t)

@[simp] theorem SearchTree.passes_leaf (ok : Bool) : (SearchTree.leaf ok).passes = ok := rfl

theorem SearchTree.passes_branch (cases : List SearchTree) :
    (SearchTree.branch cases).passes = cases.all fun tree => tree.passes := by
  induction cases with
  | nil => rfl
  | cons a rest ih =>
    change (a.passes && (SearchTree.branch rest).passes) = _
    rw [ih]
    rfl

theorem SearchTree.passes_branch_nil : (SearchTree.branch []).passes = true := by
  simp [SearchTree.passes_branch]

theorem SearchTree.passes_branch_cons {a : SearchTree} {as : List SearchTree}
    (ha : a.passes = true) (has : (SearchTree.branch as).passes = true) :
    (SearchTree.branch (a :: as)).passes = true := by
  simp only [SearchTree.passes_branch] at has ⊢
  simp [ha, has]

end Promo.UpperMulti
