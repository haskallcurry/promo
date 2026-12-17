import Promo.Semantics

namespace Promo.UpperSearch

private def eraseInstr : Instr → Option Instr
  | .staticCall (_ + 1) => none
  | i => some i

/-- In a program with only procedure 0, positive static call targets are absent. -/
def eraseUnavailableCalls (body : Body) : Body :=
  body.filterMap eraseInstr

theorem eraseUnavailableCalls_cons_static (k : Nat) (rest : Body) :
    eraseUnavailableCalls (.staticCall (k + 1) :: rest) = eraseUnavailableCalls rest := rfl

theorem eraseUnavailableCalls_cons_other {i : Instr} (rest : Body)
    (h : ∀ k, i ≠ .staticCall (k + 1)) :
    eraseUnavailableCalls (i :: rest) = i :: eraseUnavailableCalls rest := by
  cases i with
  | staticCall k =>
    cases k with
    | zero => rfl
    | succ k => exact (h k rfl).elim
  | _ => rfl

private def eraseConfig (c : Config) : Config :=
  { c with pending := eraseUnavailableCalls c.pending }

private theorem erased_single_step {body : Body} {c c' : Config}
    (hs : step [body] c = some c') :
    Steps [eraseUnavailableCalls body] (eraseConfig c) (eraseConfig c') := by
  obtain ⟨t, h, p⟩ := c
  cases p with
  | nil => simp [step] at hs
  | cons i rest =>
    cases i with
    | add d =>
      simp [step] at hs
      subst c'
      exact Steps.single rfl
    | move d =>
      simp [step] at hs
      subst c'
      exact Steps.single rfl
    | schedMove n =>
      simp [step] at hs
      subst c'
      exact Steps.single rfl
    | staticCall k =>
      cases k with
      | zero =>
        by_cases hz : t h = 0
        · simp [step, hz] at hs
          subst c'
          exact Steps.single (by simp [step, eraseConfig, eraseUnavailableCalls, eraseInstr, hz])
        · simp [step, hz, getProc?] at hs
          subst c'
          exact Steps.single (by
            simp [step, eraseConfig, eraseUnavailableCalls, eraseInstr, hz, getProc?])
      | succ k =>
        have he : getProc? [body] (k + 1) = none := by simp [getProc?]
        simp [step, he] at hs
        subst c'
        exact Steps.refl _ _
    | dynCall n =>
      by_cases ht : t (h + (n : Int)) = 0
      · simp [step, ht] at hs
        subst c'
        exact Steps.single (by simp [step, eraseConfig, eraseUnavailableCalls, eraseInstr, ht])
      · by_cases hk : t h = 0
        · simp [step, ht, hk, getProc?] at hs
          subst c'
          exact Steps.single (by
            simp [step, eraseConfig, eraseUnavailableCalls, eraseInstr, ht, hk, getProc?])
        · by_cases hneg : 0 ≤ t h
          · have hn : 0 < (t h).toNat := by omega
            have he (b : Body) : getProc? [b] (t h).toNat = none := by
              obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (t h).toNat ≠ 0)
              simp [getProc?, hv]
            simp [step, ht, hneg, he] at hs
            subst c'
            exact Steps.single (by
              simp [step, eraseConfig, eraseUnavailableCalls, eraseInstr, ht, hneg, he])
          · simp [step, ht, hneg] at hs
            subst c'
            exact Steps.single (by
              simp [step, eraseConfig, eraseUnavailableCalls, eraseInstr, ht, hneg])

/-- The halting runs considered in the one-procedure case start on a blank tape. -/
def HaltsBlank (body : Body) (out : Int) : Prop :=
  ∃ c, Steps [body] ⟨Tape.zero, 0, body⟩ c ∧ c.pending = [] ∧ c.tape c.head = out

private theorem erased_steps {body : Body} {n : Nat} {c c' : Config}
    (h : StepN [body] n c c') :
    Steps [eraseUnavailableCalls body] (eraseConfig c) (eraseConfig c') := by
  induction h with
  | refl => exact Steps.refl _ _
  | tail hs _ ih => exact (erased_single_step hs).trans ih

theorem haltsBlank_erase {body : Body} {out : Int} (h : HaltsBlank body out) :
    HaltsBlank (eraseUnavailableCalls body) out := by
  obtain ⟨c, ⟨n, hr⟩, hp, ho⟩ := h
  exact ⟨eraseConfig c, erased_steps hr, by simp [eraseConfig, eraseUnavailableCalls, hp], ho⟩

theorem haltsBlank_of_source {src : String} {body : Body} {out : Int}
    (hprocs : (decode src).procs = [body]) (h : HaltsWith src 0 out) :
    HaltsBlank body out := by
  have hz : Tape.init (decode src).xMode 0 = Tape.zero := by
    funext a
    cases (decode src).xMode <;> simp [Tape.init, Tape.zero]
  obtain ⟨c, hr, hp, ho⟩ := h
  exact ⟨c, by simpa [initConfig, getProc?, hprocs, hz] using hr, hp, ho⟩

theorem erase_sourceCost_le (body : Body) :
    bodySourceCost (eraseUnavailableCalls body) ≤ bodySourceCost body := by
  induction body with
  | nil => decide
  | cons i rest ih =>
    cases i with
    | staticCall k =>
      cases k with
      | zero =>
        simp [eraseUnavailableCalls, eraseInstr, bodySourceCost, Instr.sourceCost] at *
        omega
      | succ k =>
        change bodySourceCost (eraseUnavailableCalls rest) ≤ bodySourceCost (.staticCall (k + 1) :: rest)
        simp only [bodySourceCost, List.map_cons, List.sum_cons] at *
        omega
    | _ =>
      simp [eraseUnavailableCalls, eraseInstr, bodySourceCost, Instr.sourceCost] at *
      omega

theorem erase_sourceForm {body : Body} (hform : ∀ i ∈ body, i.sourceForm) :
    ∀ i ∈ eraseUnavailableCalls body,
      i.sourceForm ∧ ∀ k, i ≠ .staticCall k := by
  intro i hi
  obtain ⟨j, hj, hj'⟩ := List.mem_filterMap.mp hi
  have h := hform j hj
  cases j with
  | staticCall k =>
    cases k <;> simp [Instr.sourceForm, eraseInstr] at *
  | _ =>
    simp [eraseInstr] at hj'
    subst i
    exact ⟨h, by simp⟩

end Promo.UpperSearch
