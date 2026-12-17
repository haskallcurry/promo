import Promo.Semantics

namespace Promo.SmallUpper

/-- Test whether a body has only nonpositive tape updates. -/
def noPositiveAdds (body : Body) : Bool :=
  body.all fun
    | .add d => decide (d ≤ 0)
    | _ => true

private def NonpositiveAdds (body : Body) : Prop :=
  ∀ d : Int, Instr.add d ∈ body → d ≤ 0

private theorem noPositiveAdds_sound {body : Body} (h : noPositiveAdds body = true) :
    NonpositiveAdds body := by
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp h (.add d) hd)

private theorem NonpositiveAdds.tail {i : Instr} {rest : Body} (h : NonpositiveAdds (i :: rest)) :
    NonpositiveAdds rest := fun d hd => h d (List.mem_cons_of_mem _ hd)

private theorem NonpositiveAdds.append {a b : Body} (ha : NonpositiveAdds a) (hb : NonpositiveAdds b) :
    NonpositiveAdds (a ++ b) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (ha d) (hb d)

private theorem NonpositiveAdds.schedMove {rest : Body} {n : Nat} (h : NonpositiveAdds rest) :
    NonpositiveAdds (.schedMove n :: rest) := by
  intro d hd
  simp at hd
  exact h d hd

private theorem nonpositive_step {procs : List Body} {c e : Config}
    (hp : ∀ b ∈ procs, NonpositiveAdds b) (h : step procs c = some e)
    (hbody : NonpositiveAdds c.pending) (ht : ∀ a, c.tape a ≤ 0) :
    NonpositiveAdds e.pending ∧ ∀ a, e.tape a ≤ 0 := by
  rcases c with ⟨t, x, pending⟩
  cases pending with
  | nil => simp [step] at h
  | cons i rest =>
    have hr := hbody.tail
    have hb {k : Nat} {b : Body} (hg : getProc? procs k = some b) : NonpositiveAdds b :=
      hp b (List.mem_of_getElem? hg)
    cases i with
    | add d =>
      have hd := hbody d List.mem_cons_self
      cases h
      refine ⟨hr, fun a => ?_⟩
      by_cases he : a = x
      · subst a
        simp only [Tape.add_self]
        exact Int.add_nonpos (ht x) hd
      · simpa [Tape.add, he] using ht a
    | move d => cases h; exact ⟨hr, ht⟩
    | schedMove n => cases h; exact ⟨hr, ht⟩
    | staticCall k =>
      simp only [step] at h
      split at h
      · split at h
        · rename_i hg
          cases h
          exact ⟨(hb hg).append hr, ht⟩
        · cases h; exact ⟨hr, ht⟩
      · cases h; exact ⟨hr, ht⟩
    | dynCall n =>
      have hret : NonpositiveAdds (.schedMove n :: rest) := hr.schedMove
      simp only [step] at h
      split at h
      · split at h
        · split at h
          · rename_i hg
            cases h
            exact ⟨(hb hg).append hret, ht⟩
          · cases h; exact ⟨hret, ht⟩
        · cases h; exact ⟨hret, ht⟩
      · cases h; exact ⟨hret, ht⟩

private theorem nonpositive_steps {procs : List Body} {n : Nat} {c e : Config}
    (hp : ∀ b ∈ procs, NonpositiveAdds b) (h : StepN procs n c e) :
    NonpositiveAdds c.pending → (∀ a, c.tape a ≤ 0) → ∀ a, e.tape a ≤ 0 := by
  induction h with
  | refl _ => exact fun _ ht => ht
  | tail hstep _ ih =>
    intro hb ht
    obtain ⟨hb', ht'⟩ := nonpositive_step hp hstep hb ht
    exact ih hb' ht'

/-- A single procedure that only subtracts cannot produce a positive cell on blank input. -/
theorem single_noPositiveAdds_output_le_zero {body : Body} {n : Nat} {c : Config} {out : Int}
    (hbody : noPositiveAdds body = true)
    (hsteps : StepN [body] n ⟨Tape.zero, 0, body⟩ c) (hout : c.tape c.head = out) : out ≤ 0 := by
  have hb := noPositiveAdds_sound hbody
  rw [← hout]
  exact nonpositive_steps (fun b h => (List.mem_singleton.mp h).symm ▸ hb) hsteps hb
    (fun _ => Int.le_refl _) c.head

end Promo.SmallUpper
