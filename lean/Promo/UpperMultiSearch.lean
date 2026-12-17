import Promo.UpperMultiTree
import Promo.UpperMulti

namespace Promo.UpperMulti

/-- Admissible instructions after dropping static calls to absent procedures. -/
def validInstr (count : Nat) (i : Instr) : Prop :=
  i.sourceForm ∧ match i with
  | .staticCall k => k < count
  | _ => True

def validBody (count : Nat) (b : Body) : Prop :=
  allAdjacent callAdjacent b ∧ ∀ i ∈ b, validInstr count i

def bodyTableCost (procs : List Body) : Nat :=
  (procs.map bodySourceCost).sum

private theorem bodySourceCost_cons (i : Instr) (b : Body) :
    bodySourceCost (i :: b) = i.sourceCost + bodySourceCost b := rfl

theorem Instr.sourceCost_pos {i : Instr} (h : i.sourceForm) : 0 < i.sourceCost := by
  cases i <;> simp_all [Promo.Instr.sourceCost, Promo.Instr.sourceForm]

theorem length_le_bodySourceCost {b : Body} (h : ∀ i ∈ b, i.sourceForm) :
    b.length ≤ bodySourceCost b := by
  induction b with
  | nil => simp [bodySourceCost]
  | cons i b ih =>
    have hp := Instr.sourceCost_pos (h i List.mem_cons_self)
    have hl := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [bodySourceCost_cons, List.length_cons]
    omega

private def bodyAlphabet (count budget : Nat) : List Instr :=
  [.add 1, .add (-1), .move 1, .move (-1)] ++
    ((List.range' 1 (count - 1)).map Instr.staticCall).filter (fun i => i.sourceCost ≤ budget) ++
    (List.range' 1 budget).map Instr.dynCall

private theorem mem_bodyAlphabet {count budget : Nat} {i : Instr}
    (h : validInstr count i) (hle : i.sourceCost ≤ budget) :
    i ∈ bodyAlphabet count budget := by
  obtain ⟨hi, hk⟩ := h
  cases i with
  | add d =>
    rcases hi with h | h <;> subst d <;> simp [bodyAlphabet]
  | move d =>
    rcases hi with h | h <;> subst d <;> simp [bodyAlphabet]
  | staticCall k =>
    have hpos : 0 < k := hi
    have hk : k < count := hk
    simp [bodyAlphabet, hle, List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  | dynCall k =>
    have hpos : 0 < k := hi
    have hle : k ≤ budget := hle
    simp [bodyAlphabet, List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  | schedMove k => exact False.elim hi

private def nextAllowed (prev : Option Instr) (i : Instr) : Prop :=
  match prev with
  | none => True
  | some j => callAdjacent j i

instance (prev : Option Instr) (i : Instr) : Decidable (nextAllowed prev i) := by
  cases prev <;> unfold nextAllowed <;> infer_instance

/-- Check each valid body of the given cost without materializing a list of bodies. -/
def eachBody (count : Nat) : Nat → Nat → Option Instr → (Body → SearchTree) → SearchTree
  | _, 0, _, check => check []
  | 0, _ + 1, _, _ => .leaf true
  | fuel + 1, budget + 1, prev, check =>
    .branch ((bodyAlphabet count (budget + 1)).map fun i =>
      if nextAllowed prev i then
        eachBody count fuel (budget + 1 - i.sourceCost) (some i) (fun b => check (i :: b))
      else .leaf true)

private theorem eachBody_covers {count fuel budget : Nat} {prev : Option Instr}
    {check : Body → SearchTree} {b : Body}
    (hcheck : (eachBody count fuel budget prev check).passes = true)
    (hcost : bodySourceCost b = budget)
    (hfuel : budget ≤ fuel)
    (hvalid : validBody count b)
    (hprev : ∀ i, b.head? = some i → nextAllowed prev i) :
    (check b).passes = true := by
  induction b generalizing fuel budget prev check with
  | nil =>
    subst budget
    cases fuel <;> exact hcheck
  | cons i b ih =>
    have hiform := (hvalid.2 i List.mem_cons_self).1
    have hpos := Instr.sourceCost_pos hiform
    have hle : i.sourceCost ≤ budget := by rw [← hcost, bodySourceCost_cons]; omega
    have hmem := mem_bodyAlphabet (hvalid.2 i List.mem_cons_self) hle
    have ha := hprev i rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases budget with
      | zero => omega
      | succ budget =>
        simp only [eachBody, SearchTree.passes_branch, List.all_map, Function.comp_apply,
          List.all_eq_true] at hcheck
        have hcheck' := hcheck i hmem
        rw [ite_eq_left ha] at hcheck'
        rw [bodySourceCost_cons] at hcost
        apply ih hcheck' (by omega) (by omega)
        · exact ⟨hvalid.1.2, fun j hj => hvalid.2 j (List.mem_cons_of_mem _ hj)⟩
        · intro j hj
          exact hvalid.1.1 j hj

theorem eachBody_covers_empty {count budget : Nat} {check : Body → SearchTree} {b : Body}
    (hcheck : (eachBody count budget budget none check).passes = true)
    (hcost : bodySourceCost b = budget) (hvalid : validBody count b) :
    (check b).passes = true :=
  eachBody_covers hcheck hcost (Nat.le_refl _) hvalid (by intros; trivial)

/-- Check each table with the given body count and combined body cost. -/
def eachTable (count : Nat) : Nat → Nat → (List Body → SearchTree) → SearchTree
  | 0, 0, check => check []
  | 0, _ + 1, _ => .leaf true
  | 1, budget, check => eachBody count budget budget none fun b => check [b]
  | slots + 2, budget, check =>
    .branch ((List.range (budget + 1)).map fun bCost =>
      eachBody count bCost bCost none fun b =>
        eachTable count (slots + 1) (budget - bCost) (fun rest => check (b :: rest)))

theorem eachTable_covers {count slots budget : Nat} {check : List Body → SearchTree}
    {procs : List Body}
    (hcheck : (eachTable count slots budget check).passes = true)
    (hslots : procs.length = slots)
    (hcost : bodyTableCost procs = budget)
    (hvalid : ∀ b ∈ procs, validBody count b) :
    (check procs).passes = true := by
  induction procs generalizing slots budget check with
  | nil =>
    subst slots budget
    exact hcheck
  | cons b rest ih =>
    subst slots
    cases rest with
    | nil =>
      apply eachBody_covers_empty hcheck (by simpa [bodyTableCost] using hcost)
      exact hvalid b List.mem_cons_self
    | cons bp rest =>
      simp only [List.length_cons, eachTable, SearchTree.passes_branch, List.all_map,
        Function.comp_apply, List.all_eq_true] at hcheck
      have hb : bodySourceCost b ∈ List.range (budget + 1) := by
        simp [bodyTableCost] at hcost
        simp
        omega
      have htest := eachBody_covers_empty (hcheck (bodySourceCost b) hb) rfl
        (hvalid b List.mem_cons_self)
      apply ih htest rfl
      · simp [bodyTableCost] at hcost ⊢
        omega
      · intro b' hb'
        exact hvalid b' (List.mem_cons_of_mem _ hb')

/-- Check only tables of a specified entry cost and skip those with no initial active call. -/
def eachEntryCostTree (count budget entryCost : Nat) (check : List Body → Bool) : SearchTree :=
  eachBody (count + 1) entryCost entryCost none fun b =>
    if noCalls (count + 1) Tape.zero 0 b then .leaf true
    else eachTable (count + 1) count (budget - entryCost) (fun rest => .leaf (check (b :: rest)))

def eachCalledTableTree (count budget : Nat) (check : List Body → Bool) : SearchTree :=
  .branch ((List.range (budget + 1)).map fun bCost => eachEntryCostTree count budget bCost check)

noncomputable def eachCalledTable (count budget : Nat) (check : List Body → Bool) : Bool :=
  (eachCalledTableTree count budget check).passes

theorem eachCalledTable_of_eachEntryCost {count budget : Nat} {check : List Body → Bool}
    (h : ∀ i ≤ budget, (eachEntryCostTree count budget i check).passes = true) :
    eachCalledTable count budget check = true := by
  simp only [eachCalledTable, eachCalledTableTree, SearchTree.passes_branch, List.all_map,
    Function.comp_apply, List.all_eq_true, List.mem_range]
  intro i hi
  exact h i (by omega)

theorem eachCalledTable_covers {count budget : Nat} {check : List Body → Bool}
    {procs : List Body}
    (hcheck : eachCalledTable count budget check = true)
    (hslots : procs.length = count + 1)
    (hcost : bodyTableCost procs = budget)
    (hvalid : ∀ b ∈ procs, validBody (count + 1) b) :
    noCalls (count + 1) Tape.zero 0 ((getProc? procs 0).getD []) = true ∨ check procs = true := by
  cases procs with
  | nil => simp at hslots
  | cons b rest =>
    simp only [eachCalledTable, eachCalledTableTree, eachEntryCostTree, SearchTree.passes_branch,
      List.all_map, Function.comp_apply, List.all_eq_true] at hcheck
    have hb : bodySourceCost b ∈ List.range (budget + 1) := by
      simp [bodyTableCost] at hcost
      simp
      omega
    have htest := eachBody_covers_empty (hcheck (bodySourceCost b) hb) rfl
      (hvalid b List.mem_cons_self)
    by_cases hno : noCalls (count + 1) Tape.zero 0 b = true
    · exact Or.inl hno
    · right
      simp only [Bool.not_eq_true] at hno
      rw [hno] at htest
      have hres : (SearchTree.leaf (check (b :: rest))).passes = true := by
        apply eachTable_covers htest
        · simpa using hslots
        · simp [bodyTableCost] at hcost ⊢
          omega
        · intro b' hb'
          exact hvalid b' (List.mem_cons_of_mem _ hb')
      simpa using hres

end Promo.UpperMulti
