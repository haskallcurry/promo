import Promo.UpperMultiCancel
import Promo.UpperMultiReduced

namespace Promo.UpperMulti

private def prevAllows (prev : Option Instr) (i : Instr) : Bool :=
  match prev with
  | none => true
  | some p => !(cancelPair p i)

private def instrWeight (prev : Option Instr) (i : Instr) : Nat :=
  i.sourceCost + cancellationGap prev i

private def instructions (count budget : Nat) (prev : Option Instr) : List Instr :=
  (([.add 1, .add (-1), .move 1, .move (-1)] : List Instr) ++
    (List.range' 1 (count - 1)).map Instr.staticCall ++
    (List.range' 1 budget).map Instr.dynCall).filter
      (fun i => prevAllows prev i && decide (instrWeight prev i ≤ budget))

private theorem mem_instructions {count budget : Nat} {prev : Option Instr} {i : Instr}
    (h : validInstr count i) (hw : instrWeight prev i ≤ budget) (hp : prevAllows prev i = true) :
    i ∈ instructions count budget prev := by
  obtain ⟨hi, hk⟩ := h
  have hc : i.sourceCost ≤ budget := by dsimp [instrWeight] at hw; omega
  simp only [instructions, List.mem_filter, hp, decide_eq_true hw, Bool.and_self, and_true]
  cases i with
  | add d => rcases hi with rfl | rfl <;> simp
  | move d => rcases hi with rfl | rfl <;> simp
  | staticCall k =>
    have hpos : 0 < k := hi
    have hk : k < count := hk
    simp [List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  | dynCall k =>
    have hpos : 0 < k := hi
    have hle : k ≤ budget := hc
    simp [List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  | schedMove k => exact False.elim hi

private abbrev PrefixState := Option (Tape × Int)

private def advancePrefix (count : Nat) (state : PrefixState) (i : Instr) : PrefixState :=
  match state with
  | none => none
  | some (t, h) =>
    match i with
    | .add d => some (t.add h d, h)
    | .move d => some (t, h + d)
    | .schedMove k => some (t, h - k)
    | .staticCall k =>
      if decide (k < count) && decide (t h ≠ 0) then none else state
    | .dynCall k =>
      if decide (0 ≤ t h) && decide ((t h).toNat < count) && decide (t (h + k) ≠ 0)
      then none else state

private def prefixNoCalls (count : Nat) (state : PrefixState) (b : Body) : Bool :=
  match state with
  | none => false
  | some (t, h) => noCalls count t h b

private theorem prefixNoCalls_cons (count : Nat) (state : PrefixState) (i : Instr) (b : Body) :
    prefixNoCalls count state (i :: b) = prefixNoCalls count (advancePrefix count state i) b := by
  cases state with
  | none => rfl
  | some state =>
    obtain ⟨t, h⟩ := state
    cases i with
    | add d => rfl
    | move d => rfl
    | schedMove k => rfl
    | staticCall k =>
      cases he : (decide (k < count) && decide (t h ≠ 0)) <;>
        simp only [prefixNoCalls, noCalls, advancePrefix, he, Bool.not_false, Bool.not_true,
          Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
    | dynCall k =>
      cases he : (decide (0 ≤ t h) && decide ((t h).toNat < count) &&
          decide (t (h + k) ≠ 0)) <;>
        simp only [prefixNoCalls, noCalls, advancePrefix, he, Bool.not_false, Bool.not_true,
          Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]

/-- Search normalized bodies of one weight. A prefix state shares execution before the first
active entry call across all of its continuations. -/
def eachCancelledBody (count : Nat) :
    Nat → Nat → Option Instr → PrefixState → (Body → SearchTree) → SearchTree
  | _, 0, _, state, check =>
    if state.isSome then .leaf true else check []
  | 0, _ + 1, _, _, _ => .leaf true
  | fuel + 1, budget + 1, prev, state, check =>
    .branch ((instructions count (budget + 1) prev).map fun i =>
      eachCancelledBody count fuel (budget + 1 - instrWeight prev i) (some i)
        (advancePrefix count state i) (fun b => check (i :: b)))

private theorem eachCancelledBody_covers {count fuel budget : Nat} {prev : Option Instr}
    {state : PrefixState} {check : Body → SearchTree} {b : Body}
    (hcheck : (eachCancelledBody count fuel budget prev state check).passes = true)
    (hcost : cancelBodyCostFrom prev b = budget)
    (hfuel : budget ≤ fuel)
    (hvalid : cancelValidBody count b)
    (hprev : ∀ i, b.head? = some i → prevAllows prev i = true) :
    prefixNoCalls count state b = true ∨ (check b).passes = true := by
  induction b generalizing fuel budget prev state check with
  | nil =>
    cases state with
    | some state =>
      obtain ⟨t, h⟩ := state
      exact Or.inl rfl
    | none =>
      subst budget
      cases fuel <;> exact Or.inr hcheck
  | cons i b ih =>
    have hs : 0 < i.sourceCost := Instr.sourceCost_pos (hvalid.2 i List.mem_cons_self).1
    have hcost' : instrWeight prev i + cancelBodyCostFrom (some i) b = budget := hcost
    have hw : 0 < instrWeight prev i := by dsimp [instrWeight]; omega
    have hwle : instrWeight prev i ≤ budget := by omega
    have hm := mem_instructions (hvalid.2 i List.mem_cons_self) hwle (hprev i rfl)
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases budget with
      | zero => omega
      | succ budget =>
        simp only [eachCancelledBody, SearchTree.passes_branch, List.all_map, Function.comp_apply,
          List.all_eq_true] at hcheck
        rw [prefixNoCalls_cons]
        exact ih (hcheck _ hm) (by omega) (by omega)
          ⟨hvalid.1.2, fun j hj => hvalid.2 j (List.mem_cons_of_mem _ hj)⟩
          (fun j hj => by simp [prevAllows, hvalid.1.1 j hj])

private theorem eachCancelledBody_covers_tail {count cost : Nat}
    {check : Body → SearchTree} {b : Body}
    (hcheck : (eachCancelledBody count cost cost none none check).passes = true)
    (hcost : cancelBodyCostFrom none b = cost) (hv : cancelValidBody count b) :
    (check b).passes = true := by
  have he := eachCancelledBody_covers hcheck hcost (Nat.le_refl _) hv (by simp [prevAllows])
  simpa [prefixNoCalls] using he

/-- Search tables with a fixed normalized body count and weight. -/
def eachCancelledTable (count : Nat) : Nat → Nat → (List Body → SearchTree) → SearchTree
  | 0, 0, check => check []
  | 0, _ + 1, _ => .leaf true
  | 1, budget, check => eachCancelledBody count budget budget none none fun b => check [b]
  | slots + 2, budget, check =>
    .branch ((List.range (budget + 1)).map fun bCost =>
      eachCancelledBody count bCost bCost none none fun b =>
        eachCancelledTable count (slots + 1) (budget - bCost) (fun rest => check (b :: rest)))

private theorem eachCancelledTable_covers {count slots budget : Nat} {check : List Body → SearchTree}
    {p : List Body}
    (hcheck : (eachCancelledTable count slots budget check).passes = true)
    (hslots : p.length = slots)
    (hcost : cancelTableCost p = budget)
    (hvalid : ∀ b ∈ p, cancelValidBody count b) :
    (check p).passes = true := by
  induction p generalizing slots budget check with
  | nil =>
    subst slots budget
    exact hcheck
  | cons b rest ih =>
    subst slots
    cases rest with
    | nil =>
      apply eachCancelledBody_covers_tail hcheck (by simpa [cancelTableCost] using hcost)
      exact hvalid b List.mem_cons_self
    | cons bp rest =>
      simp only [List.length_cons, eachCancelledTable, SearchTree.passes_branch, List.all_map,
        Function.comp_apply, List.all_eq_true] at hcheck
      have hb : cancelBodyCostFrom none b ∈ List.range (budget + 1) := by
        simp [cancelTableCost] at hcost
        simp
        omega
      have htest := eachCancelledBody_covers_tail (hcheck (cancelBodyCostFrom none b) hb) rfl
        (hvalid b List.mem_cons_self)
      apply ih htest rfl
      · simp [cancelTableCost] at hcost ⊢
        omega
      · intro b' hb'
        exact hvalid b' (List.mem_cons_of_mem _ hb')

def cancelledEntryCostTree (count budget cost : Nat) (check : List Body → Bool) : SearchTree :=
  eachCancelledBody (count + 1) cost cost none (some (Tape.zero, 0)) fun main =>
    eachCancelledTable (count + 1) count (budget - cost) (fun rest => .leaf (check (main :: rest)))

theorem cancelledEntryCostTree_covers {count budget cost : Nat} {check : List Body → Bool}
    {main : Body} {rest : List Body}
    (hcheck : (cancelledEntryCostTree count budget cost check).passes = true)
    (hslots : rest.length = count)
    (hcost : cancelTableCost (main :: rest) = budget)
    (hentry : cancelBodyCostFrom none main = cost)
    (hvalid : ∀ b ∈ main :: rest, cancelValidBody (count + 1) b) :
    noCalls (count + 1) Tape.zero 0 main = true ∨ check (main :: rest) = true := by
  have hm := eachCancelledBody_covers hcheck hentry (Nat.le_refl _) (hvalid _ List.mem_cons_self)
      (by simp [prevAllows])
  rcases hm with hn | ht
  · exact Or.inl hn
  · right
    have hw : cancelTableCost rest = budget - cost := by
      simp [cancelTableCost, hentry] at hcost ⊢
      omega
    have he := eachCancelledTable_covers ht hslots hw
      (fun b hb => hvalid b (List.mem_cons_of_mem _ hb))
    simpa using he

/-- Check only entry weights that leave positive tail weight. -/
def cancelledExactTailTree (count total : Nat) (check : List Body → Bool) : SearchTree :=
  .branch ((List.range total).map fun entry => cancelledEntryCostTree count total entry check)

theorem cancelledExactTailTree_of_entries {count total : Nat} {check : List Body → Bool}
    (h : ∀ entry < total, (cancelledEntryCostTree count total entry check).passes = true) :
    (cancelledExactTailTree count total check).passes = true := by
  simpa only [cancelledExactTailTree, SearchTree.passes_branch, List.all_map, Function.comp_apply,
    List.all_eq_true, List.mem_range] using h

theorem cancelledEntryCost_of_exact_tail_tree {count total entry : Nat} {check : List Body → Bool}
    (h : (cancelledExactTailTree count total check).passes = true) (he : entry < total) :
    (cancelledEntryCostTree count total entry check).passes = true := by
  simp only [cancelledExactTailTree, SearchTree.passes_branch, List.all_map, Function.comp_apply,
    List.all_eq_true, List.mem_range] at h
  exact h entry he

/-- Check only splits with positive tail weight, up to the total weight limit. -/
def cancelledTailTree (count budget : Nat) (check : List Body → Bool) : SearchTree :=
  .branch ((List.range (budget + 1)).map fun total =>
    .branch ((List.range total).map fun entry => cancelledEntryCostTree count total entry check))

theorem cancelledTailTree_of_entry_checks {count budget : Nat} {check : List Body → Bool}
    (h : ∀ total ≤ budget, ∀ entry < total,
      (cancelledEntryCostTree count total entry check).passes = true) :
    (cancelledTailTree count budget check).passes = true := by
  simp only [cancelledTailTree, SearchTree.passes_branch, List.all_map, Function.comp_apply,
    List.all_eq_true, List.mem_range]
  intro total ht entry he
  exact h total (by omega) entry he

theorem cancelledEntryCost_of_tail_tree {count budget total entry : Nat} {check : List Body → Bool}
    (h : (cancelledTailTree count budget check).passes = true) (ht : total ≤ budget)
    (he : entry < total) : (cancelledEntryCostTree count total entry check).passes = true := by
  simp only [cancelledTailTree, SearchTree.passes_branch, List.all_map, Function.comp_apply,
    List.all_eq_true, List.mem_range] at h
  exact h total (by omega) entry he

end Promo.UpperMulti
