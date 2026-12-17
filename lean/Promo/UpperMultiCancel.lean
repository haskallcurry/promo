import Promo.UpperMultiCancelSteps
import Promo.UpperMultiSearch

namespace Promo.UpperMulti

open UpperSearch (Cancels CancelsTo)

/-- The arithmetic and movement pairs that do nothing when executed consecutively. -/
def cancelPair : Instr → Instr → Bool
  | .add a, .add b => b == -a
  | .move a, .move b => b == -a
  | _, _ => false

theorem cancelPair_sound {a b : Instr} (h : cancelPair a b = true) : Cancels a b := by
  cases a <;> cases b <;> simp [cancelPair] at h
  all_goals subst_vars
  · exact .adds _
  · exact .moves _

/-- A forbidden adjacency between two calls accounts for two erased instructions. -/
def cancellationGap (prev : Option Instr) (i : Instr) : Nat :=
  match prev with
  | none => 0
  | some p => if callAdjacent p i then 0 else 2

def cancelBodyCostFrom (prev : Option Instr) : Body → Nat
  | [] => 0
  | i :: rest => i.sourceCost + cancellationGap prev i + cancelBodyCostFrom (some i) rest

def cancelTableCost (p : List Body) : Nat :=
  (p.map (cancelBodyCostFrom none)).sum

def cancelValidBody (count : Nat) (b : Body) : Prop :=
  allAdjacent (fun a b => cancelPair a b = false) b ∧ ∀ i ∈ b, validInstr count i

theorem bodySourceCost_le_cancelBodyCostFrom (prev : Option Instr) (b : Body) :
    bodySourceCost b ≤ cancelBodyCostFrom prev b := by
  induction b generalizing prev with
  | nil => exact Nat.zero_le _
  | cons i b ih =>
    simp only [bodySourceCost, List.map_cons, List.sum_cons, cancelBodyCostFrom]
    have hb := ih (some i)
    unfold bodySourceCost at hb
    omega

private theorem cancellationGap_le_two (prev : Option Instr) (i : Instr) :
    cancellationGap prev i ≤ 2 := by
  cases prev with
  | none => exact Nat.zero_le _
  | some p => simp only [cancellationGap]; split <;> omega

private theorem bodyCost_change_prev (b : Body) (prev next : Option Instr) :
    cancelBodyCostFrom prev b ≤ cancelBodyCostFrom next b + 2 := by
  cases b with
  | nil => exact Nat.zero_le _
  | cons i b =>
    simp only [cancelBodyCostFrom]
    have h := cancellationGap_le_two prev i
    omega

private theorem bodyCost_delete_pair (prev : Option Instr) (pre suf : Body) {a b : Instr}
    (h : Cancels a b) :
    cancelBodyCostFrom prev (pre ++ suf) ≤ cancelBodyCostFrom prev (pre ++ a :: b :: suf) := by
  induction pre generalizing prev with
  | nil =>
    have ha : a.sourceCost = 1 := by cases h <;> rfl
    have hb : b.sourceCost = 1 := by cases h <;> rfl
    have hs := bodyCost_change_prev suf prev (some b)
    simp only [List.nil_append, cancelBodyCostFrom, ha, hb]
    omega
  | cons i pre ih =>
    simp only [List.cons_append, cancelBodyCostFrom]
    exact Nat.add_le_add_left (ih (some i)) _

private theorem bodyCost_eq_source_aux (b : Body) (prev : Option Instr)
    (hadj : allAdjacent callAdjacent b)
    (hprev : ∀ p i, prev = some p → b.head? = some i → callAdjacent p i) :
    cancelBodyCostFrom prev b = bodySourceCost b := by
  induction b generalizing prev with
  | nil => rfl
  | cons i b ih =>
    have hg : cancellationGap prev i = 0 := by
      cases prev with
      | none => rfl
      | some p => simp [cancellationGap, hprev p i rfl rfl]
    simp only [cancelBodyCostFrom, hg, Nat.add_zero, bodySourceCost, List.map_cons, List.sum_cons]
    exact congrArg (i.sourceCost + ·) (ih (some i) hadj.2 (by
      intro p j hp hj
      cases hp
      exact hadj.1 j hj))

theorem cancelBodyCost_eq_bodySourceCost {b : Body} (h : allAdjacent callAdjacent b) :
    cancelBodyCostFrom none b = bodySourceCost b :=
  bodyCost_eq_source_aux b none h (by simp)

theorem cancelTableCost_eq_bodyTableCost {p : List Body}
    (h : ∀ b ∈ p, allAdjacent callAdjacent b) : cancelTableCost p = bodyTableCost p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    simp only [cancelTableCost, bodyTableCost, List.map_cons, List.sum_cons]
    rw [cancelBodyCost_eq_bodySourceCost (h i List.mem_cons_self)]
    exact congrArg (bodySourceCost i + ·) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem exists_inverse_pair {b : Body}
    (h : ¬allAdjacent (fun a b => cancelPair a b = false) b) :
    ∃ (pre : Body) (a c : Instr) (suf : Body), b = pre ++ a :: c :: suf ∧ cancelPair a c = true := by
  induction b with
  | nil => exact (h trivial).elim
  | cons a b ih =>
    cases b with
    | nil => exact (h ⟨by simp, trivial⟩).elim
    | cons c suf =>
      cases he : cancelPair a c with
      | false =>
        have ht : ¬allAdjacent (fun a b => cancelPair a b = false) (c :: suf) := by
          intro ht
          apply h
          refine ⟨?_, ht⟩
          intro j hj
          cases hj
          exact he
        obtain ⟨pre, i, j, suf', hs, hj⟩ := ih ht
        exact ⟨a :: pre, i, j, suf', by simp only [List.cons_append, ← hs], hj⟩
      | true => exact ⟨[], a, c, suf, rfl, he⟩

private def tableInstrCount (p : List Body) : Nat :=
  (p.map List.length).sum

private theorem exists_cancelled_table_aux (p : List Body) {out : Int}
    (hvalid : ∀ b ∈ p, ∀ i ∈ b, validInstr p.length i)
    (hh : ZeroHaltsWith p out) :
    ∃ q, q.length = p.length ∧ cancelTableCost q ≤ cancelTableCost p ∧
      (∀ b ∈ q, cancelValidBody q.length b) ∧ ZeroHaltsWith q out := by
  by_cases hred : ∀ b ∈ p, allAdjacent (fun a b => cancelPair a b = false) b
  · exact ⟨p, rfl, Nat.le_refl _, fun b hb => ⟨hred b hb, hvalid b hb⟩, hh⟩
  · obtain ⟨b, hb, hbad⟩ : ∃ b ∈ p, ¬allAdjacent (fun a b => cancelPair a b = false) b := by
      apply Classical.byContradiction
      intro hn
      exact hred fun b hb => Classical.byContradiction fun hbad => hn ⟨b, hb, hbad⟩
    obtain ⟨pre, i, j, suf, rfl, hpair⟩ := exists_inverse_pair hbad
    obtain ⟨front, back, hp⟩ := List.append_of_mem hb
    let q := front ++ (pre ++ suf) :: back
    have hlen : q.length = p.length := by simp [q, hp]
    have hcount : tableInstrCount q < tableInstrCount p := by
      simp [tableInstrCount, q, hp]
      omega
    have hc : cancelTableCost q ≤ cancelTableCost p := by
      have hs := bodyCost_delete_pair none pre suf (cancelPair_sound hpair)
      simp [cancelTableCost, q, hp]
      omega
    have hqvalid : ∀ b ∈ q, ∀ i ∈ b, validInstr q.length i := by
      rw [hlen]
      intro b hqb a ha
      simp only [q, List.mem_append, List.mem_cons] at hqb
      rcases hqb with hfront | heq | hback
      · exact hvalid b (by simp [hp, hfront]) a ha
      · subst b
        have hab : a ∈ pre ++ i :: j :: suf := by
          simpa only [List.mem_append, List.mem_cons] using
            (List.mem_append.mp ha).imp id (fun hs => Or.inr (Or.inr hs))
        exact hvalid _ (by simp [hp]) a hab
      · exact hvalid b (by simp [hp, hback]) a ha
    have hrel : CancelTableRel p q := by
      rw [hp]
      exact CancelTableRel.append_left front (CancelTableRel.cons
        ((CancelsTo.refl pre).append (.drop (cancelPair_sound hpair) (CancelsTo.refl suf)))
        (CancelTableRel.refl back))
    obtain ⟨r, hrlen, hrle, hrvalid, hr⟩ := exists_cancelled_table_aux q hqvalid (cancel_halts hrel hh)
    exact ⟨r, hrlen.trans hlen, Nat.le_trans hrle hc, hrvalid, hr⟩
termination_by tableInstrCount p

/-- Cancel inverse pairs throughout a pruned procedure table without increasing its cost
or changing the output of a halting execution. Procedure indices stay fixed. -/
theorem exists_cancelled_table {p : List Body} {out : Int}
    (hvalid : ∀ b ∈ p, validBody p.length b) (hh : ZeroHaltsWith p out) :
    ∃ q, q.length = p.length ∧ cancelTableCost q ≤ bodyTableCost p ∧
      (∀ b ∈ q, cancelValidBody q.length b) ∧ ZeroHaltsWith q out := by
  have heq := cancelTableCost_eq_bodyTableCost (fun b hb => (hvalid b hb).1)
  rw [← heq]
  exact exists_cancelled_table_aux p (fun b hb => (hvalid b hb).2) hh

end Promo.UpperMulti
