import Promo.UpperMultiCancel
import Promo.UpperSearch.Words

namespace Promo.UpperMulti

open UpperSearch (CancelsTo)

/-- Put an inverse movement pair into each gap charged by cancellation. -/
private def padCallsFrom (prev : Option Instr) : Body → Body
  | [] => []
  | i :: rest =>
    let next := i :: padCallsFrom (some i) rest
    if cancellationGap prev i = 0 then next else .move 1 :: .move (-1) :: next

private theorem pad_rel (prev : Option Instr) (b : Body) : CancelsTo (padCallsFrom prev b) b := by
  induction b generalizing prev with
  | nil => exact .nil
  | cons i b ih =>
    unfold padCallsFrom
    split
    · exact .keep i (ih (some i))
    · exact .drop (.moves 1) (.keep i (ih (some i)))

private theorem gap_eq_two {prev : Option Instr} {i : Instr} (h : cancellationGap prev i ≠ 0) :
    cancellationGap prev i = 2 := by
  cases prev with
  | none => exact (h rfl).elim
  | some p =>
    by_cases ha : callAdjacent p i <;> simp [cancellationGap, ha] at h ⊢

private theorem pad_cost (prev : Option Instr) (b : Body) :
    bodySourceCost (padCallsFrom prev b) = cancelBodyCostFrom prev b := by
  induction b generalizing prev with
  | nil => rfl
  | cons i b ih =>
    simp only [padCallsFrom, cancelBodyCostFrom]
    split
    · rename_i h
      simp only [h, bodySourceCost, List.map_cons, List.sum_cons, Nat.add_zero]
      simpa only [bodySourceCost] using congrArg (i.sourceCost + ·) (ih (some i))
    · rename_i h
      have hg := gap_eq_two h
      simp only [hg, bodySourceCost, List.map_cons, List.sum_cons, Instr.sourceCost]
      have he := ih (some i)
      unfold bodySourceCost at he
      omega

private theorem pad_form (prev : Option Instr) (b : Body) (hform : ∀ i ∈ b, i.sourceForm) :
    ∀ i ∈ padCallsFrom prev b, i.sourceForm := by
  induction b generalizing prev with
  | nil => simp [padCallsFrom]
  | cons i b ih =>
    have ht := ih (some i) (fun j hj => hform j (List.mem_cons_of_mem _ hj))
    have hi := hform i List.mem_cons_self
    intro j hj
    unfold padCallsFrom at hj
    split at hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact ht j hj
    · simp only [List.mem_cons] at hj
      rcases hj with rfl | rfl | rfl | hj
      · exact .inl rfl
      · exact .inr rfl
      · exact hi
      · exact ht j hj

private theorem adjacent_eq_instr (a b : Instr) : callAdjacent a b ↔ Instr.callAdjacent a b := by
  cases a <;> cases b <;> simp only [Instr.callAdjacent] <;> exact of_decide_eq_true rfl

private theorem pad_adjacent (prev : Option Instr) (b : Body) :
    allAdjacent Instr.callAdjacent (padCallsFrom prev b) ∧
      (∀ a i, prev = some a → (padCallsFrom prev b).head? = some i → Instr.callAdjacent a i) := by
  induction b generalizing prev with
  | nil => exact ⟨trivial, by simp [padCallsFrom]⟩
  | cons i b ih =>
    obtain ⟨ht, hnext⟩ := ih (some i)
    have hi : allAdjacent Instr.callAdjacent (i :: padCallsFrom (some i) b) :=
      ⟨fun j hj => hnext i j rfl hj, ht⟩
    simp only [padCallsFrom]
    split
    · rename_i hg
      refine ⟨hi, ?_⟩
      intro a j ha hj
      cases ha
      cases hj
      apply (adjacent_eq_instr a i).mp
      simpa [cancellationGap] using hg
    · refine ⟨⟨?_, ⟨?_, hi⟩⟩, ?_⟩
      · intro j hj
        cases hj
        trivial
      · intro j hj
        cases hj
        cases i <;> trivial
      · intro a j _ hj
        cases hj
        cases a <;> trivial

/-- The single-procedure bound also applies to a normalized entry body with charged
call gaps. The inverse pairs fill the gaps at their recorded cost. -/
theorem checkSingleProcedure_cancelled_body_sound {budget : Nat} {bound z : Int}
    {except : List Body} {quick : UpperSearch.BodyCheck}
    (hc : UpperSearch.checkSingleProcedure budget bound except quick = true)
    (hexcept : ∀ b ∈ except, SmallUpper.NoHalt [b] ⟨Tape.zero, 0, b⟩)
    (hbound : (budget : Int) ≤ bound) {body : Body}
    (hcost : cancelBodyCostFrom none body ≤ budget)
    (hform : ∀ i ∈ body, i.sourceForm)
    (hh : ZeroHaltsWith [body] z) : z ≤ bound := by
  let padded := padCallsFrom none body
  have hrel : CancelTableRel [padded] [body] :=
    CancelTableRel.cons (pad_rel none body) (CancelTableRel.refl [])
  have hf : UpperSearch.HaltsBlank padded z := cancel_halts_reverse hrel hh
  exact UpperSearch.checkSingleProcedure_body_sound hc hexcept hbound
    ((pad_cost none body).symm ▸ hcost) (pad_form none body hform) (pad_adjacent none body).1 hf

end Promo.UpperMulti
