import Promo.UpperMulti

namespace Promo.UpperMulti

private theorem step_some_of_pending {procs : List Body} {c : Config} (h : c.pending ≠ []) :
    ∃ d, step procs c = some d := by
  obtain ⟨t, h, p⟩ := c
  cases p with
  | nil => contradiction
  | cons i rest =>
    cases i <;> simp only [step]
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · split
      · split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · split
      · split
        · split <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- A halting run of two concatenated instruction lists first completes the first list. -/
theorem split_halt {procs : List Body} {n : Nat} {t : Tape} {h : Int}
    {body rest : Body} {c : Config}
    (hs : StepN procs n ⟨t, h, body ++ rest⟩ c) (hc : c.pending = []) :
    ∃ k m t' h', n = k + m ∧
      StepN procs k ⟨t, h, body⟩ ⟨t', h', []⟩ ∧
      StepN procs m ⟨t', h', rest⟩ c := by
  induction n generalizing t h body rest c with
  | zero =>
    cases hs
    simp at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨0, 0, t, h, rfl, .refl _, .refl _⟩
  | succ n ih =>
    cases body with
    | nil => exact ⟨0, n + 1, t, h, by simp, .refl _, hs⟩
    | cons i b =>
      cases hs with
      | @tail _ _ mid _ hstep hsteps =>
        obtain ⟨⟨t', h', b'⟩, hstep'⟩ :=
          step_some_of_pending (procs := procs) (c := ⟨t, h, i :: b⟩) (by simp)
        have hmid := StepN.step_append (suffix := rest) hstep'
        rw [hstep] at hmid
        cases hmid
        obtain ⟨k, m, t'', h'', hk, hb, hr⟩ := ih hsteps hc
        exact ⟨k + 1, m, t'', h'', by omega, .tail hstep' hb, hr⟩

private abbrev procBody (p : List Body) (k : Nat) : Body :=
  (getProc? p k).getD []

private theorem step_static_target (p : List Body) (t : Tape) (h : Int) (k : Nat) (r : Body) :
    step p ⟨t, h, .staticCall k :: r⟩ =
      some ⟨t, h, (if t h ≠ 0 then procBody p k else []) ++ r⟩ := by
  by_cases h0 : t h = 0
  · simp [step, h0]
  · cases hg : getProc? p k <;> simp [step, h0, hg, procBody]

private abbrev dynTarget (p : List Body) (t : Tape) (h : Int) (k : Nat) : Body :=
  if t (h + k) ≠ 0 ∧ 0 ≤ t h then procBody p (t h).toNat else []

private theorem step_dyn_target (p : List Body) (t : Tape) (h : Int) (k : Nat) (r : Body) :
    step p ⟨t, h, .dynCall k :: r⟩ =
      some ⟨t, h + k, dynTarget p t h k ++ .schedMove k :: r⟩ := by
  by_cases h0 : t (h + k) = 0
  · simp [step, h0]
  · by_cases hge : 0 ≤ t h
    · cases hg : getProc? p (t h).toNat <;> simp [step, h0, hge, hg, procBody, dynTarget]
    · simp [step, h0, hge]


/-- A procedure can be erased if it returns all direct head movement and all direct writes, and
its calls never target the entry procedure. Dynamic calls are allowed at the entry position with
its cell unchanged because this position has a nonzero guard when the procedure is invoked. -/
def quietBody (offset delta : Int) : Body → Bool
  | [] => offset == 0 && delta == 0
  | .add d :: rest => (offset == 0) && quietBody offset (delta + d) rest
  | .move d :: rest => quietBody (offset + d) delta rest
  | .staticCall k :: rest => (0 < k) && quietBody offset delta rest
  | .dynCall _ :: rest => (offset == 0) && (delta == 0) && quietBody offset delta rest
  | .schedMove _ :: _ => false

/-- All positive indices refer to procedures whose completed calls act as the identity. -/
def quietTail (procs : List Body) : Prop :=
  ∀ k, 0 < k → quietBody 0 0 (procBody procs k) = true

theorem quietTail_cons {main : Body} {rest : List Body}
    (h : ∀ b ∈ rest, quietBody 0 0 b = true) : quietTail (main :: rest) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    change quietBody 0 0 (rest[k]?.getD []) = true
    cases e : rest[k]? with
    | none => rfl
    | some b =>
      exact h b (List.mem_of_getElem? e)

private theorem quiet_run {p : List Body} (hq : quietTail p) (n : Nat) :
    ∀ {t : Tape} {h off d : Int} {b : Body} {c : Config},
      StepN p n ⟨t.add h d, h + off, b⟩ c → c.pending = [] →
      quietBody off d b = true → t h ≠ 0 → c.tape = t ∧ c.head = h := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t h off d b c hr hc hb hnz
    have finish {m : Nat} {t' : Tape} {h' : Int} {b' : Body}
        (hm : m < n) (hr' : StepN p m ⟨t', h', b'⟩ c) (hb' : quietBody 0 0 b' = true)
        (hnz' : t' h' ≠ 0) : c.tape = t' ∧ c.head = h' := by
      exact ih m hm (by simpa [Tape.add_zero_eq] using hr') hc hb' hnz'
    cases n with
    | zero =>
      cases hr
      change b = [] at hc
      subst b
      have ⟨hoff, hd⟩ : off = 0 ∧ d = 0 := by simpa [quietBody] using hb
      subst off d
      simp [Tape.add_zero_eq]
    | succ n =>
      cases b with
      | nil =>
        cases hr with
        | tail hs _ => simp [step] at hs
      | cons i b =>
        cases hr with
        | tail hs hr =>
          cases i with
          | add a =>
            have ⟨hoff, ht⟩ : off = 0 ∧ quietBody off (d + a) b = true := by
              simpa [quietBody] using hb
            subst off
            simp only [step, Int.add_zero, Option.some.injEq] at hs
            cases hs
            rw [Tape.add_add_self] at hr
            exact ih n (by omega) (by simpa using hr) hc ht hnz
          | move a =>
            have ht : quietBody (off + a) d b = true := hb
            simp only [step, Option.some.injEq] at hs
            cases hs
            rw [Int.add_assoc] at hr
            exact ih n (by omega) hr hc ht hnz
          | schedMove a => simp [quietBody] at hb
          | staticCall k =>
            have ⟨hk, ht⟩ : 0 < k ∧ quietBody off d b = true := by
              simpa [quietBody] using hb
            rw [step_static_target] at hs
            cases hs
            by_cases h0 : t.add h d (h + off) = 0
            · simp [h0] at hr
              exact ih n (by omega) hr hc ht hnz
            · rw [ite_eq_left h0] at hr
              obtain ⟨nr, mr, tr, hret, hm, hbody, hremain⟩ := split_halt hr hc
              have ⟨ht', hh'⟩ := ih nr (by omega)
                (t := t.add h d) (h := h + off) (off := 0) (d := 0)
                (b := procBody p k) (c := ⟨tr, hret, []⟩)
                (by simpa [Tape.add_zero_eq] using hbody) rfl (hq k hk) h0
              change tr = t.add h d at ht'
              change hret = h + off at hh'
              subst tr hret
              exact ih mr (by omega) hremain hc ht hnz
          | dynCall a =>
            have ⟨⟨hoff, hd⟩, ht⟩ : (off = 0 ∧ d = 0) ∧ quietBody off d b = true := by
              simpa [quietBody] using hb
            subst off d
            simp only [Tape.add_zero_eq, Int.add_zero] at hs
            rw [step_dyn_target] at hs
            cases hs
            obtain ⟨k, m, t', h', hm, hb', hr'⟩ := split_halt hr hc
            have heq : t' = t ∧ h' = h + a := by
              by_cases hg : t (h + a) ≠ 0 ∧ 0 ≤ t h
              · unfold dynTarget at hb'
                rw [ite_eq_left hg] at hb'
                exact ih k (by omega) (t := t) (h := h + a) (off := 0) (d := 0)
                  (by simpa [Tape.add_zero_eq] using hb') rfl
                  (hq (t h).toNat (by omega)) hg.1
              · simp only [dynTarget, hg, ite_false] at hb'
                cases hb' with
                | refl => exact ⟨rfl, rfl⟩
                | tail hs _ => simp [step] at hs
            obtain ⟨rfl, rfl⟩ := heq
            cases hr' with
            | refl => simp at hc
            | tail hs hr' =>
              simp only [step, Option.some.injEq] at hs
              cases hs
              have hh : h + (a : Int) - a = h := by omega
              rw [hh] at hr'
              exact finish (by omega) hr' ht hnz

private theorem quiet_run_zero {p : List Body} (hq : quietTail p) {n : Nat}
    {t : Tape} {h : Int} {b : Body} {c : Config}
    (hr : StepN p n ⟨t, h, b⟩ c) (hc : c.pending = [])
    (hb : quietBody 0 0 b = true) (hnz : t h ≠ 0) : c.tape = t ∧ c.head = h := by
  exact quiet_run hq n (by simpa [Tape.add_zero_eq] using hr) hc hb hnz

/-- Erasing the non-entry procedures with identity returns preserves halting outputs. -/
theorem project_quietTail {main : Body} {rest : List Body} (hq : quietTail (main :: rest))
    (n : Nat) :
    ∀ {t : Tape} {h : Int} {b : Body} {c : Config},
      StepN (main :: rest) n ⟨t, h, b⟩ c → c.pending = [] →
      Steps [main] ⟨t, h, b⟩ c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t h b c hrun hhalt
    cases n with
    | zero =>
      cases hrun
      exact Steps.refl _ _
    | succ n =>
      cases b with
      | nil =>
        cases hrun with
        | tail hs _ => simp [step] at hs
      | cons i b =>
        cases hrun with
        | tail hs hsteps =>
          have next {next : Config} (hp : step [main] ⟨t, h, i :: b⟩ = some next)
              (hp' : StepN (main :: rest) n next c) : Steps [main] ⟨t, h, i :: b⟩ c := by
            exact (Steps.single hp).trans (ih n (by omega) hp' hhalt)
          cases i with
          | add d => exact next hs hsteps
          | move d => exact next hs hsteps
          | schedMove d => exact next hs hsteps
          | staticCall k =>
            rw [step_static_target] at hs
            cases hs
            by_cases h0 : t h = 0
            · simpa [h0] using next (by simp [step_static_target, h0]) hsteps
            · cases k with
              | zero =>
                exact next (by simp [step_static_target, procBody, getProc?]) hsteps
              | succ k =>
                rw [ite_eq_left h0] at hsteps
                obtain ⟨nr, mr, tr, hr, hm, hb, hremain⟩ := split_halt hsteps hhalt
                obtain ⟨ht, hh⟩ := quiet_run_zero hq hb rfl (hq (k + 1) (by omega)) h0
                change tr = t at ht
                change hr = h at hh
                subst tr hr
                apply Steps.trans (Steps.single (c2 := ⟨t, h, b⟩) (by
                  simp [step_static_target, procBody, getProc?, h0]))
                exact ih mr (by omega) hremain hhalt
          | dynCall d =>
            rw [step_dyn_target] at hs
            cases hs
            by_cases hg : t (h + d) ≠ 0 ∧ 0 ≤ t h
            · by_cases hk : (t h).toNat = 0
              · exact next (by simp [step_dyn_target, dynTarget, hk, procBody, getProc?]) hsteps
              · unfold dynTarget at hsteps
                rw [ite_eq_left hg] at hsteps
                obtain ⟨nr, mr, tr, hr, hm, hb, hremain⟩ := split_halt hsteps hhalt
                obtain ⟨ht, hh⟩ := quiet_run_zero hq hb rfl (hq _ (by omega)) hg.1
                change tr = t at ht
                change hr = h + (d : Int) at hh
                subst tr hr
                have hnone : getProc? [main] (t h).toNat = none := by
                  simp [getProc?]
                  omega
                apply Steps.trans (Steps.single (c2 := ⟨t, h + d, .schedMove d :: b⟩) (by
                  simp [step_dyn_target, dynTarget, procBody, hnone]))
                exact ih mr (by omega) hremain hhalt
            · exact next (by simp [step_dyn_target, dynTarget, hg]) hsteps

theorem ZeroHaltsWith.quietTail {main : Body} {rest : List Body} {out : Int}
    (hh : ZeroHaltsWith (main :: rest) out) (hq : quietTail (main :: rest)) :
    ZeroHaltsWith [main] out := by
  obtain ⟨c, ⟨n, hn⟩, hp, ho⟩ := hh
  exact ⟨c, project_quietTail hq n hn hp, hp, ho⟩

end Promo.UpperMulti
