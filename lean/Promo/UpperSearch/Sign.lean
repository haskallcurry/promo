import Promo.UpperSearch.Reduction
import Promo.SmallUpper

namespace Promo.UpperSearch

/-- Reverse arithmetic updates while preserving all movements and calls. -/
def flipSignInstr : Instr → Instr
  | .add d => .add (-d)
  | i => i

/-- Change the sign of all tape updates in a procedure. -/
def flipSign (body : Body) : Body := body.map flipSignInstr

@[simp] theorem flipSignInstr_involutive (i : Instr) : flipSignInstr (flipSignInstr i) = i := by
  cases i <;> simp [flipSignInstr]

@[simp] theorem flipSign_nil : flipSign [] = [] := rfl

@[simp] theorem flipSign_cons (i : Instr) (rest : Body) :
    flipSign (i :: rest) = flipSignInstr i :: flipSign rest := rfl

@[simp] theorem flipSign_append (a b : Body) : flipSign (a ++ b) = flipSign a ++ flipSign b := by
  simp [flipSign]

@[simp] theorem flipSign_involutive (body : Body) : flipSign (flipSign body) = body := by
  induction body with
  | nil => rfl
  | cons i rest ih => simp [ih]

@[simp] theorem flipSign_length (body : Body) : (flipSign body).length = body.length := by
  simp [flipSign]

@[simp] theorem flipSignInstr_sourceCost (i : Instr) : (flipSignInstr i).sourceCost = i.sourceCost := by
  cases i <;> rfl

@[simp] theorem flipSign_sourceCost (body : Body) : bodySourceCost (flipSign body) = bodySourceCost body := by
  induction body with
  | nil => rfl
  | cons i rest ih => simpa [bodySourceCost] using congrArg (i.sourceCost + ·) ih

/-- Negate each tape value and flip the updates in the pending body. -/
def flipConfig (c : Config) : Config := ⟨fun a => -c.tape a, c.head, flipSign c.pending⟩

private theorem tapeAdd_flip (t : Tape) (h d : Int) :
    (Tape.add (fun a => -t a) h (-d)) = fun a => -(t.add h d a) := by
  funext a
  by_cases ha : a = h <;> simp [Tape.add, ha, Int.neg_add]

/-- With one procedure, a dynamic call enters exactly when its selector is zero
and its guard is nonzero. -/
private theorem step_dynCall_singleton (b : Body) (t : Tape) (h : Int) (n : Nat) (rest : Body) :
    step [b] ⟨t, h, .dynCall n :: rest⟩ =
      some ⟨t, h + (n : Int),
        (if t h = 0 ∧ t (h + (n : Int)) ≠ 0 then b else []) ++ .schedMove n :: rest⟩ := by
  by_cases hg : t (h + (n : Int)) = 0
  · simp [step, hg]
  by_cases hk : t h = 0
  · simp [step, hg, hk, getProc?]
  by_cases hn : 0 ≤ t h
  · have hindex : [b].length ≤ (t h).toNat := by simp; omega
    simp [step, hg, hk, hn, getProc?, List.getElem?_eq_none hindex]
  · simp [step, hg, hk, hn]

private theorem step_flipSign (body : Body) (c : Config) :
    step [flipSign body] (flipConfig c) = (step [body] c).map flipConfig := by
  obtain ⟨t, h, pending⟩ := c
  cases pending with
  | nil => rfl
  | cons i rest =>
    cases i with
    | add d => simp [flipConfig, flipSignInstr, step, tapeAdd_flip]
    | move d => rfl
    | schedMove n => rfl
    | staticCall k =>
      cases k <;> by_cases ht : t h = 0 <;> simp [flipConfig, flipSignInstr, step, getProc?, ht]
    | dynCall n =>
      change step [flipSign body] ⟨fun a => -t a, h, .dynCall n :: flipSign rest⟩ = _
      rw [step_dynCall_singleton, step_dynCall_singleton]
      simp only [ne_eq, Int.neg_eq_zero, Option.map_some, flipConfig, flipSign_append, flipSign_cons, flipSignInstr]
      split <;> rfl

/-- Sign reversal takes the same number of steps and negates the resulting tape. -/
theorem stepN_flipSign {body : Body} {n : Nat} {c e : Config} (h : StepN [body] n c e) :
    StepN [flipSign body] n (flipConfig c) (flipConfig e) := by
  induction h with
  | refl _ => exact .refl _
  | tail hstep _ ih => exact .tail (by rw [step_flipSign, hstep]; rfl) ih

@[simp] theorem flipConfig_blank (body : Body) :
    flipConfig ⟨Tape.zero, 0, body⟩ = ⟨Tape.zero, 0, flipSign body⟩ := by
  rfl

/-- For a singleton procedure table, sign reversal negates the halting output. -/
theorem haltsBlank_flipSign {body : Body} {z : Int} (h : HaltsBlank body z) :
    HaltsBlank (flipSign body) (-z) := by
  obtain ⟨c, ⟨n, hs⟩, hp, hz⟩ := h
  exact ⟨flipConfig c, ⟨n, by simpa using stepN_flipSign hs⟩,
    by simp [flipConfig, hp], by simp [flipConfig, hz]⟩

theorem haltsBlank_flipSign_iff {body : Body} {z : Int} :
    HaltsBlank (flipSign body) z ↔ HaltsBlank body (-z) := by
  constructor
  · intro h
    simpa using haltsBlank_flipSign h
  · intro h
    simpa using haltsBlank_flipSign h

theorem noHalt_flipSign {body : Body} (h : SmallUpper.NoHalt [body] ⟨Tape.zero, 0, body⟩) :
    SmallUpper.NoHalt [flipSign body] ⟨Tape.zero, 0, flipSign body⟩ := by
  intro n c hrun hp
  have hs : StepN [body] n ⟨Tape.zero, 0, body⟩ (flipConfig c) := by
    simpa using stepN_flipSign hrun
  exact h hs (by simp [flipConfig, hp])

end Promo.UpperSearch
