import Promo.UpperMulti
import Promo.UpperSearch.Cancellation

namespace Promo.UpperMulti

open UpperSearch (Cancels CancelsTo)

/-- Corresponding procedure slots agree up to deletion of adjacent inverse pairs. -/
def CancelTableRel (p q : List Body) : Prop :=
  ∀ k, Option.Rel CancelsTo (getProc? p k) (getProc? q k)

namespace CancelTableRel

theorem refl (p : List Body) : CancelTableRel p p := by
  intro k
  cases getProc? p k with
  | none => exact .none
  | some b => exact .some (CancelsTo.refl b)

theorem cons {p q : List Body} {b c : Body} (hb : CancelsTo b c) (h : CancelTableRel p q) :
    CancelTableRel (b :: p) (c :: q) := by
  intro k
  cases k with
  | zero => exact .some hb
  | succ k => exact h k

theorem append_left (pre : List Body) {p q : List Body} (h : CancelTableRel p q) :
    CancelTableRel (pre ++ p) (pre ++ q) := by
  induction pre with
  | nil => exact h
  | cons b pre ih => exact cons (CancelsTo.refl b) ih

end CancelTableRel

private theorem related_defaults {a b : Option Body} (h : Option.Rel CancelsTo a b) :
    CancelsTo (a.getD []) (b.getD []) := by
  cases h with
  | none => exact .nil
  | some h => exact h

private theorem lookup_related {p q : List Body} (h : CancelTableRel p q) (k : Nat) :
    CancelsTo ((getProc? p k).getD []) ((getProc? q k).getD []) :=
  related_defaults (h k)

private theorem step_static_target (p : List Body) (t : Tape) (head : Int) (k : Nat) (r : Body) :
    step p ⟨t, head, .staticCall k :: r⟩ =
      some ⟨t, head, (if t head ≠ 0 then (getProc? p k).getD [] else []) ++ r⟩ := by
  by_cases h : t head = 0
  · simp [step, h]
  · cases e : getProc? p k <;> simp [step, h, e]

private theorem step_dyn_target (p : List Body) (t : Tape) (head : Int) (k : Nat) (r : Body) :
    step p ⟨t, head, .dynCall k :: r⟩ = some ⟨t, head + k,
      (if t (head + k) ≠ 0 ∧ 0 ≤ t head then (getProc? p (t head).toNat).getD [] else []) ++
        .schedMove k :: r⟩ := by
  by_cases hg : t (head + k) = 0
  · simp [step, hg]
  · by_cases ht : 0 ≤ t head
    · cases e : getProc? p (t head).toNat <;> simp [step, hg, ht, e]
    · simp [step, ht, hg]

private theorem step_keep {p q : List Body} {r r' : Body}
    (hp : CancelTableRel p q) (hr : CancelsTo r r') (t : Tape) (head : Int) (i : Instr) :
    ∃ t' head' pending pending',
      step p ⟨t, head, i :: r⟩ = some ⟨t', head', pending⟩ ∧
      step q ⟨t, head, i :: r'⟩ = some ⟨t', head', pending'⟩ ∧ CancelsTo pending pending' := by
  cases i with
  | add v => exact ⟨t.add head v, head, r, r', rfl, rfl, hr⟩
  | move v => exact ⟨t, head + v, r, r', rfl, rfl, hr⟩
  | schedMove k => exact ⟨t, head - (k : Int), r, r', rfl, rfl, hr⟩
  | staticCall k =>
    refine ⟨t, head, _, _, step_static_target .., step_static_target .., CancelsTo.append ?_ hr⟩
    split
    · exact lookup_related hp k
    · exact .nil
  | dynCall k =>
    refine ⟨t, head + k, _, _, step_dyn_target .., step_dyn_target ..,
      CancelsTo.append ?_ (.keep _ hr)⟩
    split
    · exact lookup_related hp (t head).toNat
    · exact .nil

private theorem step_drop {p : List Body} {rest : Body} {i j : Instr}
    (h : Cancels i j) (t : Tape) (head : Int) :
    ∃ c, step p ⟨t, head, i :: j :: rest⟩ = some c ∧ step p c = some ⟨t, head, rest⟩ := by
  cases h with
  | adds v =>
    refine ⟨⟨t.add head v, head, _⟩, rfl, ?_⟩
    simp [step, Tape.add_add_self, Int.add_right_neg, Tape.add_zero_eq]
  | moves v =>
    refine ⟨⟨t, head + v, _⟩, rfl, ?_⟩
    simp [step, Int.add_assoc, Int.add_right_neg]

private theorem run_cancel {p q : List Body} (hp : CancelTableRel p q) (n : Nat) :
    ∀ {t head a b out}, CancelsTo a b → StepN p n ⟨t, head, a⟩ out →
      out.pending = [] → Steps q ⟨t, head, b⟩ out := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t head a b out hrel hrun hout
    cases hrel with
    | nil =>
      cases hrun with
      | refl => exact Steps.refl _ _
      | tail hstep _ => simp [step] at hstep
    | keep i hrest =>
      cases hrun with
      | refl => simp at hout
      | @tail m _ _ _ hstep htail =>
        obtain ⟨t', h', a', b', hs, hs', hnext⟩ := step_keep hp hrest t head i
        rw [hs] at hstep
        cases hstep
        exact (Steps.single hs').trans (ih m (by omega) hnext htail hout)
    | drop hpair hrest =>
      cases hrun with
      | refl => simp at hout
      | @tail m _ _ _ hstep htail =>
        obtain ⟨mid, hs, hs'⟩ := step_drop (p := p) hpair t head
        rw [hs] at hstep
        cases hstep
        cases htail with
        | refl => simp [StepN.halting_step_none hout] at hs'
        | @tail k _ _ _ hs'' htail =>
          rw [hs'] at hs''
          cases hs''
          exact ih k (by omega) hrest htail hout

/-- Deleting inverse pairs throughout a procedure table preserves halting output. -/
theorem cancel_halts {p q : List Body} {out : Int} (hp : CancelTableRel p q)
    (hh : ZeroHaltsWith p out) : ZeroHaltsWith q out := by
  obtain ⟨c, ⟨n, hn⟩, hc, ho⟩ := hh
  exact ⟨c, run_cancel hp n (lookup_related hp 0) hn hc, hc, ho⟩

private theorem run_removed_tail {p : List Body} {t : Tape} {head : Int} {a b : Body}
    (h : CancelsTo a b) (hb : b = []) : Steps p ⟨t, head, a⟩ ⟨t, head, b⟩ := by
  induction h with
  | nil => exact Steps.refl _ _
  | keep _ _ _ => simp at hb
  | drop hpair _ ih =>
    obtain ⟨_, hs, hs'⟩ := step_drop (p := p) hpair t head
    exact (Steps.single hs).trans ((Steps.single hs').trans (ih hb))

private theorem run_expand {p q : List Body} (hp : CancelTableRel p q) (n : Nat) :
    ∀ {t head a b out}, CancelsTo a b → StepN q n ⟨t, head, b⟩ out →
      out.pending = [] → Steps p ⟨t, head, a⟩ out := by
  induction n with
  | zero =>
    intro t head a b out hrel hrun hout
    cases hrun
    exact run_removed_tail hrel hout
  | succ n ihn =>
    intro t head a b out hrel hrun hout
    induction hrel with
    | nil =>
      cases hrun with
      | tail hs _ => simp [step] at hs
    | keep i hrest _ =>
      cases hrun with
      | tail hstep htail =>
        obtain ⟨t', h', a', b', hs, hs', hnext⟩ := step_keep hp hrest t head i
        rw [hs'] at hstep
        cases hstep
        exact (Steps.single hs).trans (ihn hnext htail hout)
    | drop hpair _ ih =>
      obtain ⟨_, hs, hs'⟩ := step_drop (p := p) hpair t head
      exact (Steps.single hs).trans ((Steps.single hs').trans (ih hrun))

/-- Inserting inverse pairs throughout a procedure table preserves halting output. -/
theorem cancel_halts_reverse {p q : List Body} {out : Int} (hp : CancelTableRel p q)
    (hh : ZeroHaltsWith q out) : ZeroHaltsWith p out := by
  obtain ⟨c, ⟨n, hn⟩, hc, ho⟩ := hh
  exact ⟨c, run_expand hp n (lookup_related hp 0) hn hc, hc, ho⟩

end Promo.UpperMulti
