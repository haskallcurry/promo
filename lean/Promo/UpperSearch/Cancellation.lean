import Promo.UpperSearch.Reduction

namespace Promo.UpperSearch

inductive Cancels : Instr → Instr → Prop where
  | adds (delta : Int) : Cancels (.add delta) (.add (-delta))
  | moves (delta : Int) : Cancels (.move delta) (.move (-delta))

/-- Two pending instruction lists can differ by deleting adjacent inverse arithmetic or moves. -/
inductive CancelsTo : Body → Body → Prop where
  | nil : CancelsTo [] []
  | keep (i : Instr) : CancelsTo a b → CancelsTo (i :: a) (i :: b)
  | drop : Cancels i j → CancelsTo a b → CancelsTo (i :: j :: a) b

namespace CancelsTo

theorem refl (a : Body) : CancelsTo a a := by
  induction a with
  | nil => exact .nil
  | cons i _ ih => exact .keep i ih

theorem append {a b c d : Body} (hab : CancelsTo a b) (hcd : CancelsTo c d) :
    CancelsTo (a ++ c) (b ++ d) := by
  induction hab with
  | nil => exact hcd
  | keep i _ ih => exact .keep i ih
  | drop h _ ih => exact .drop h ih

private theorem single_keep {body body' rest rest' : Body}
    (hbody : CancelsTo body body') (hrest : CancelsTo rest rest')
    (t : Tape) (head : Int) (i : Instr) :
    ∃ t' head' pending pending',
      step [body] ⟨t, head, i :: rest⟩ = some ⟨t', head', pending⟩ ∧
      step [body'] ⟨t, head, i :: rest'⟩ = some ⟨t', head', pending'⟩ ∧
      CancelsTo pending pending' := by
  cases i with
  | add v =>
    exact ⟨t.add head v, head, rest, rest', rfl, rfl, hrest⟩
  | move v =>
    exact ⟨t, head + v, rest, rest', rfl, rfl, hrest⟩
  | schedMove k =>
    exact ⟨t, head - (k : Int), rest, rest', rfl, rfl, hrest⟩
  | staticCall k =>
    cases k with
    | zero =>
      by_cases hg : t head = 0
      · exact ⟨t, head, rest, rest', by simp [step, hg], by simp [step, hg], hrest⟩
      · exact ⟨t, head, body ++ rest, body' ++ rest',
          by simp [step, hg, getProc?], by simp [step, hg, getProc?], hbody.append hrest⟩
    | succ k =>
      exact ⟨t, head, rest, rest', by simp [step, getProc?], by simp [step, getProc?], hrest⟩
  | dynCall k =>
    let dest := head + (k : Int)
    have hs := CancelsTo.keep (.schedMove k) hrest
    by_cases hg : t dest = 0
    · exact ⟨t, dest, _, _, by simp [step, dest, hg], by simp [step, dest, hg], hs⟩
    · by_cases hk : t head = 0
      · exact ⟨t, dest, _, _, by simp [step, dest, hg, hk, getProc?],
          by simp [step, dest, hg, hk, getProc?], hbody.append hs⟩
      · by_cases hneg : 0 ≤ t head
        · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (t head).toNat ≠ 0)
          exact ⟨t, dest, _, _, by simp [step, dest, hg, hneg, getProc?, hn],
            by simp [step, dest, hg, hneg, getProc?, hn], hs⟩
        · exact ⟨t, dest, _, _, by simp [step, dest, hg, hneg], by simp [step, dest, hg, hneg], hs⟩

private theorem single_drop {body rest : Body} {i j : Instr}
    (h : Cancels i j) (t : Tape) (head : Int) :
    ∃ c, step [body] ⟨t, head, i :: j :: rest⟩ = some c ∧
      step [body] c = some ⟨t, head, rest⟩ := by
  cases h with
  | adds v =>
    refine ⟨⟨t.add head v, head, _⟩, rfl, ?_⟩
    simp [step, Tape.add_add_self, Int.add_right_neg, Tape.add_zero_eq]
  | moves v =>
    refine ⟨⟨t, head + v, _⟩, rfl, ?_⟩
    simp [step, Int.add_assoc, Int.add_right_neg]

private theorem simulated {body body' : Body} (hbody : CancelsTo body body') :
    ∀ n {t head pending pending' out},
      CancelsTo pending pending' →
      StepN [body] n ⟨t, head, pending⟩ out →
      out.pending = [] →
      Steps [body'] ⟨t, head, pending'⟩ out := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t head pending pending' out hrel hrun hout
    cases hrel with
    | nil =>
      cases hrun with
      | refl => exact Steps.refl _ _
      | tail hstep _ => simp [step] at hstep
    | keep i hrest =>
      cases hrun with
      | refl => simp at hout
      | @tail m _ c _ hstep htail =>
        obtain ⟨t', h', p, p', hs, hs', hp⟩ := single_keep hbody hrest t head i
        rw [hs] at hstep
        cases hstep
        exact (Steps.single hs').trans (ih m (by omega) hp htail hout)
    | drop hpair hrest =>
      cases hrun with
      | refl => simp at hout
      | @tail m _ c _ hstep htail =>
        obtain ⟨mid, hs, hs'⟩ := single_drop (body := body) hpair t head
        rw [hs] at hstep
        cases hstep
        cases htail with
        | refl =>
          rw [StepN.halting_step_none hout] at hs'
          contradiction
        | @tail k _ c' _ hs'' htail =>
          rw [hs'] at hs''
          cases hs''
          exact ih k (by omega) hrest htail hout

/-- Cancellation preserves the output of any halting single-procedure run. -/
theorem haltsBlank {body body' : Body} {z : Int} (h : CancelsTo body body')
    (hrun : HaltsBlank body z) : HaltsBlank body' z := by
  obtain ⟨c, ⟨n, hn⟩, hp, hz⟩ := hrun
  exact ⟨c, simulated h n h hn hp, hp, hz⟩

end CancelsTo

end Promo.UpperSearch
