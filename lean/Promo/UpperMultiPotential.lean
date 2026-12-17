import Promo.UpperMultiCertificate

namespace Promo.UpperMulti

private def procCredit (credits : List Nat) (k : Nat) : Nat :=
  credits[k]?.getD 0

private def instrCredit (credits : List Nat) : Instr → Nat
  | .add d => d.toNat
  | .move _ | .schedMove _ => 0
  | .staticCall k => procCredit credits k
  | .dynCall _ => credits.foldl max 0

private def pendingCredit (credits : List Nat) (b : Body) : Nat :=
  (b.map (instrCredit credits)).sum

private theorem pendingCredit_cons (credits : List Nat) (i : Instr) (b : Body) :
    pendingCredit credits (i :: b) = instrCredit credits i + pendingCredit credits b := rfl

private theorem pendingCredit_append (credits : List Nat) (a b : Body) :
    pendingCredit credits (a ++ b) = pendingCredit credits a + pendingCredit credits b := by
  simp [pendingCredit, List.sum_append]

private theorem start_le_foldl_max (xs : List Nat) (a : Nat) :
    a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons b xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem mem_le_foldl_max {xs : List Nat} {n : Nat} (h : n ∈ xs) (a : Nat) :
    n ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons b xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right _ _) (start_le_foldl_max _ _)
    · exact ih hm _

private theorem find_credit_le_max (credits : List Nat) (k : Nat) :
    procCredit credits k ≤ credits.foldl max 0 := by
  cases h : credits[k]? with
  | none => simp [procCredit, h]
  | some c =>
    simp only [procCredit, h, Option.getD_some]
    exact mem_le_foldl_max (List.mem_of_getElem? h) 0

private def validCredits (procs : List Body) (credits : List Nat) : Prop :=
  ∀ k b, getProc? procs k = some b → pendingCredit credits b ≤ procCredit credits k

private def budgetInvariant (credits : List Nat) (bound : Int) (c : Config) : Prop :=
  ∀ a, c.tape a + (pendingCredit credits c.pending : Int) ≤ bound

private theorem budgetInvariant_step {p : List Body} {credits : List Nat} {bound : Int}
    (hvalid : validCredits p credits) {c c' : Config} (hs : step p c = some c')
    (hi : budgetInvariant credits bound c) : budgetInvariant credits bound c' := by
  obtain ⟨t, h, b⟩ := c
  cases b with
  | nil => simp [step] at hs
  | cons i b =>
    have hcredit :
        pendingCredit credits (i :: b) = instrCredit credits i + pendingCredit credits b :=
      pendingCredit_cons credits i b
    have reduce {head : Int} {r : Body}
        (hle : pendingCredit credits r ≤ pendingCredit credits (i :: b)) :
        budgetInvariant credits bound ⟨t, head, r⟩ := by
      intro a
      have hh := hi a
      change t a + (pendingCredit credits (i :: b) : Int) ≤ bound at hh
      change t a + (pendingCredit credits r : Int) ≤ bound
      omega
    cases i with
    | add d =>
      simp only [step, Option.some.injEq] at hs
      subst c'
      intro a
      have hh := hi a
      change t a + (pendingCredit credits (.add d :: b) : Int) ≤ bound at hh
      have hd : d ≤ (d.toNat : Int) := by omega
      change (t.add h d) a + (pendingCredit credits b : Int) ≤ bound
      by_cases ha : a = h
      · subst a
        simp only [Tape.add_self]
        simp only [hcredit, instrCredit, Int.natCast_add] at hh
        omega
      · rw [Tape.add_other _ ha]
        rw [hcredit] at hh
        omega
    | move d =>
      simp only [step, Option.some.injEq] at hs
      subst c'
      exact reduce (by omega)
    | schedMove n =>
      simp only [step, Option.some.injEq] at hs
      subst c'
      exact reduce (by omega)
    | staticCall k =>
      by_cases hz : t h = 0
      · simp [step, hz] at hs
        subst c'
        exact reduce (by omega)
      · cases hb : getProc? p k with
        | none =>
          simp [step, hz, hb] at hs
          subst c'
          exact reduce (by omega)
        | some body =>
          simp [step, hz, hb] at hs
          subst c'
          apply reduce
          rw [pendingCredit_append, hcredit]
          exact Nat.add_le_add_right (hvalid k body hb) _
    | dynCall n =>
      have hsched (r : Body) : pendingCredit credits (.schedMove n :: r) = pendingCredit credits r := by
        simp [pendingCredit_cons, instrCredit]
      by_cases hz : t (h + n) = 0
      · simp [step, hz] at hs
        subst c'
        exact reduce (by rw [hsched]; omega)
      · by_cases hge : 0 ≤ t h
        · cases hb : getProc? p (t h).toNat with
          | none =>
            simp [step, hz, hge, hb] at hs
            subst c'
            exact reduce (by rw [hsched]; omega)
          | some body =>
            simp [step, hz, hge, hb] at hs
            subst c'
            apply reduce
            rw [pendingCredit_append, hsched, hcredit]
            exact Nat.add_le_add_right (Nat.le_trans (hvalid _ _ hb) (find_credit_le_max credits _)) _
        · simp [step, hz, hge] at hs
          subst c'
          exact reduce (by rw [hsched]; omega)

private theorem budgetInvariant_steps {p : List Body} {credits : List Nat} {bound : Int}
    (hvalid : validCredits p credits) {n : Nat} {co ce : Config} (hs : StepN p n co ce)
    (hi : budgetInvariant credits bound co) : budgetInvariant credits bound ce := by
  induction hs with
  | refl => exact hi
  | tail hstep _ ih => exact ih (budgetInvariant_step hvalid hstep hi)

private theorem upper_from_credits {p : List Body} {credits : List Nat} {bound out : Int}
    (hvalid : validCredits p credits)
    (hle : (pendingCredit credits ((getProc? p 0).getD []) : Int) ≤ bound)
    (hh : ZeroHaltsWith p out) : out ≤ bound := by
  obtain ⟨c, ⟨n, hn⟩, hp, ho⟩ := hh
  have hv : budgetInvariant credits bound ⟨Tape.zero, 0, (getProc? p 0).getD []⟩ := by
    intro a
    simpa [Tape.zero] using hle
  have hc := budgetInvariant_steps hvalid hn hv c.head
  change c.tape c.head + (pendingCredit credits c.pending : Int) ≤ bound at hc
  simpa [hp, ho, pendingCredit] using hc

/-- Absence of positive additions implies a nonpositive output even when procedures recurse. -/
def checkNonpositive (p : List Body) : Bool :=
  p.all fun b => b.all fun i => match i with
  | .add d => decide (d ≤ 0)
  | _ => true

private theorem noPositive_zero_credit {b : Body}
    (h : b.all (fun i => match i with | .add d => decide (d ≤ 0) | _ => true) = true) :
    pendingCredit [] b = 0 := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [pendingCredit_cons, ih h.2]
    cases i <;> simp [instrCredit, procCredit] at h ⊢
    omega

theorem checkNonpositive_sound {p : List Body} {out : Int}
    (h : checkNonpositive p = true) (hh : ZeroHaltsWith p out) : out ≤ 0 := by
  have hvalid : validCredits p [] := by
    intro k b hb
    have hm : b ∈ p := List.mem_of_getElem? hb
    simp [noPositive_zero_credit (List.all_eq_true.mp h b hm)]
  have he : pendingCredit [] ((getProc? p 0).getD []) = 0 := by
    cases hb : getProc? p 0 with
    | none => rfl
    | some b =>
      exact noPositive_zero_credit (List.all_eq_true.mp h b (List.mem_of_getElem? hb))
  exact upper_from_credits hvalid (by simp [he]) hh

private def flatEntryInstr : Instr → Bool
  | .dynCall _ => false
  | .staticCall k => k != 0
  | _ => true

private def flatTailInstr : Instr → Bool
  | .staticCall _ | .dynCall _ => false
  | _ => true

private theorem flat_entry_credit (b : Body) (credits : List Nat) (c d : Nat)
    (h : b.all flatEntryInstr = true) :
    pendingCredit (c :: credits) b = pendingCredit (d :: credits) b := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [pendingCredit_cons, pendingCredit_cons, ih h.2]
    cases i with
    | staticCall k =>
      cases k <;> simp [flatEntryInstr, instrCredit, procCredit] at h ⊢
    | dynCall n => simp [flatEntryInstr] at h
    | add d => rfl
    | move d => rfl
    | schedMove n => rfl

private theorem flat_tail_credit (b : Body) (credits : List Nat)
    (h : b.all flatTailInstr = true) :
    pendingCredit credits b = pendingCredit [] b := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [pendingCredit_cons, pendingCredit_cons, ih h.2]
    cases i <;> simp_all [instrCredit, flatTailInstr]

/-- For an entry procedure that calls arithmetic-only procedures, count the maximum
possible positive additions without simulating the tape. -/
def checkFlat (bound : Nat) : List Body → Bool
  | [] => true
  | main :: tails =>
    main.all flatEntryInstr && tails.all (fun b => b.all flatTailInstr) &&
      decide (pendingCredit (0 :: tails.map (pendingCredit [])) main ≤ bound)

theorem checkFlat_sound {bound : Nat} {p : List Body} {out : Int}
    (h : checkFlat bound p = true) (hh : ZeroHaltsWith p out) : out ≤ (bound : Int) := by
  cases p with
  | nil =>
    apply upper_from_credits (credits := []) _ _ hh
    · intro k b hg
      simp [getProc?] at hg
    · simp [getProc?, pendingCredit]
  | cons main rest =>
    simp only [checkFlat, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨he, ht⟩, hb⟩ := h
    let tailCredits := rest.map (pendingCredit [])
    let cap := pendingCredit (0 :: tailCredits) main
    let credits := cap :: tailCredits
    have hm : pendingCredit credits main = cap := flat_entry_credit main tailCredits cap 0 he
    have hv : validCredits (main :: rest) credits := by
      intro k b hk
      cases k with
      | zero =>
        have : b = main := by simpa [getProc?, eq_comm] using hk
        subst b
        simpa [credits, procCredit] using Nat.le_of_eq hm
      | succ k =>
        have hget : rest[k]? = some b := hk
        have hmem : b ∈ rest := List.mem_of_getElem? hget
        rw [flat_tail_credit b credits (List.all_eq_true.mp ht b hmem)]
        change pendingCredit [] b ≤ (tailCredits[k]?).getD 0
        simp [tailCredits, hget]
    apply upper_from_credits hv _ hh
    simpa [getProc?, hm] using hb


end Promo.UpperMulti
