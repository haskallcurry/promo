import Promo.Shortcuts

namespace Promo.UpperMulti

/-- Drop static calls to indices outside the procedure table. -/
def pruneBody (count : Nat) (body : Body) : Body :=
  body.filter fun i =>
    match i with
    | .staticCall k => k < count
    | _ => true

/-- The procedure indices are unchanged when pruning static calls. -/
def prune (procs : List Body) : List Body :=
  procs.map (pruneBody procs.length)

@[simp] theorem prune_length (procs : List Body) : (prune procs).length = procs.length := by
  simp [prune]

private abbrev pruneConfig (count : Nat) (c : Config) : Config :=
  ⟨c.tape, c.head, pruneBody count c.pending⟩

@[simp] private theorem pruneBody_add (count : Nat) (d : Int) (rest : Body) :
    pruneBody count (.add d :: rest) = .add d :: pruneBody count rest := by
  simp [pruneBody]

@[simp] private theorem pruneBody_move (count : Nat) (d : Int) (rest : Body) :
    pruneBody count (.move d :: rest) = .move d :: pruneBody count rest := by
  simp [pruneBody]

@[simp] private theorem pruneBody_dynCall (count n : Nat) (rest : Body) :
    pruneBody count (.dynCall n :: rest) = .dynCall n :: pruneBody count rest := by
  simp [pruneBody]

@[simp] private theorem pruneBody_schedMove (count n : Nat) (rest : Body) :
    pruneBody count (.schedMove n :: rest) = .schedMove n :: pruneBody count rest := by
  simp [pruneBody]

private theorem pruneBody_append (n : Nat) (a b : Body) :
    pruneBody n (a ++ b) = pruneBody n a ++ pruneBody n b := by
  simp [pruneBody, List.filter_append]

private theorem prune_getProc (procs : List Body) (k : Nat) :
    getProc? (prune procs) k = (getProc? procs k).map (pruneBody procs.length) := by
  simp [getProc?, prune]

private theorem prune_step {procs : List Body} {c c' : Config}
    (hs : step procs c = some c') :
    Steps (prune procs) (pruneConfig procs.length c) (pruneConfig procs.length c') := by
  obtain ⟨t, h, p⟩ := c
  cases p with
  | nil => simp [step] at hs
  | cons i rest =>
    cases i with
    | add d =>
      simp only [step, Option.some.injEq] at hs
      subst c'
      exact Steps.add_step t h d _
    | move d =>
      simp only [step, Option.some.injEq] at hs
      subst c'
      exact Steps.move_step t h d _
    | staticCall k =>
      by_cases hk : k < procs.length
      · apply Steps.single
        by_cases hz : t h = 0
        · simp [step, hz] at hs
          subst c'
          simp [pruneBody, hk, step, hz]
        · cases hp : getProc? procs k with
          | none =>
            simp [getProc?, Nat.not_le.mpr hk] at hp
          | some b =>
            simp [step, hz, hp] at hs
            subst c'
            change step (prune procs)
              ⟨t, h, pruneBody procs.length (.staticCall k :: rest)⟩ = _
            have hpr : pruneBody procs.length (.staticCall k :: rest) =
                .staticCall k :: pruneBody procs.length rest := by simp [pruneBody, hk]
            simp [hpr, step, hz, prune_getProc, hp, pruneBody_append]
      · have hp : getProc? procs k = none := by
          simp [getProc?, Nat.le_of_not_gt hk]
        have heq : c' = ⟨t, h, rest⟩ := by
          by_cases hz : t h = 0 <;> simpa [step, hz, hp, eq_comm] using hs
        subst c'
        have hpr : pruneBody procs.length (.staticCall k :: rest) =
            pruneBody procs.length rest := by simp [pruneBody, hk]
        rw [show pruneConfig procs.length ⟨t, h, .staticCall k :: rest⟩ =
          pruneConfig procs.length ⟨t, h, rest⟩ by simp [hpr]]
        exact Steps.refl _ _
    | dynCall n =>
      apply Steps.single
      change step (prune procs) ⟨t, h, .dynCall n :: pruneBody procs.length rest⟩ = _
      by_cases hz : t (h + (n : Int)) = 0
      · simp [step, hz] at hs
        subst c'
        simp [step, hz]
      · by_cases hk : 0 ≤ t h
        · cases hp : getProc? procs (t h).toNat with
          | none =>
            simp [step, hz, hk, hp] at hs
            subst c'
            simp [step, hz, hk, hp, prune_getProc]
          | some b =>
            simp [step, hz, hk, hp] at hs
            subst c'
            simp [step, hz, hk, hp, prune_getProc, pruneBody_append]
        · simp [step, hz, hk] at hs
          subst c'
          simp [step, hz, hk]
    | schedMove n =>
      simp only [step, Option.some.injEq] at hs
      subst c'
      exact Steps.schedMove_step t h n _

theorem prune_steps {procs : List Body} {c c' : Config} (hs : Steps procs c c') :
    Steps (prune procs) (pruneConfig procs.length c) (pruneConfig procs.length c') := by
  obtain ⟨n, hn⟩ := hs
  induction hn with
  | refl _ => exact Steps.refl _ _
  | tail hstep _ ih => exact (prune_step hstep).trans ih

/-- Halting on an all-zero tape, with the head initially at zero. -/
def ZeroHaltsWith (procs : List Body) (out : Int) : Prop :=
  ∃ c : Config, Steps procs ⟨Tape.zero, 0, (getProc? procs 0).getD []⟩ c ∧
    c.pending = [] ∧ c.tape c.head = out

theorem zeroHaltsWith_zeroInp {src : String} {out : Int} (h : HaltsWith src 0 out) :
    ZeroHaltsWith (decode src).procs out := by
  have ht (xMode : Bool) : Tape.init xMode 0 = Tape.zero := by
    funext a
    cases xMode
    · rfl
    · by_cases h : a = 0 <;> simp [Tape.init, Tape.zero, h]
  simpa [HaltsWith, ZeroHaltsWith, initConfig, ht] using h

theorem ZeroHaltsWith.prune_static {procs : List Body} {out : Int}
    (hh : ZeroHaltsWith procs out) : ZeroHaltsWith (prune procs) out := by
  obtain ⟨c, hsteps, hhalt, hout⟩ := hh
  refine ⟨pruneConfig procs.length c, ?_, by simp [hhalt, pruneBody], hout⟩
  have hs := prune_steps hsteps
  have hinit : (getProc? (prune procs) 0).getD [] =
      pruneBody procs.length ((getProc? procs 0).getD []) := by
    rw [prune_getProc]
    cases getProc? procs 0 <;> rfl
  simpa only [hinit] using hs

theorem pruneBody_sourceCost_le (n : Nat) (b : Body) :
    bodySourceCost (pruneBody n b) ≤ bodySourceCost b := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons i b ih =>
    cases i with
    | staticCall k =>
      by_cases hk : k < n <;> simp [pruneBody, bodySourceCost, hk] at ih ⊢ <;> omega
    | add d => simpa [bodySourceCost] using Nat.add_le_add_left ih (Instr.add d).sourceCost
    | move d => simpa [bodySourceCost] using Nat.add_le_add_left ih (Instr.move d).sourceCost
    | dynCall k =>
      simpa [bodySourceCost] using Nat.add_le_add_left ih (Instr.dynCall k).sourceCost
    | schedMove k =>
      simpa [bodySourceCost] using Nat.add_le_add_left ih (Instr.schedMove k).sourceCost

theorem prune_sourceCost_le (procs : List Body) :
    ((prune procs).map bodySourceCost).sum ≤ (procs.map bodySourceCost).sum := by
  simp only [prune, List.map_map, Function.comp_def]
  generalize procs.length = n
  induction procs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (pruneBody_sourceCost_le n p) ih


/-- Execute a body until the first call with an existing target and a nonzero guard. -/
def noCalls (count : Nat) (t : Tape) (h : Int) : Body → Bool
  | [] => true
  | .add d :: rest => noCalls count (t.add h d) h rest
  | .move d :: rest => noCalls count t (h + d) rest
  | .schedMove k :: rest => noCalls count t (h - k) rest
  | .staticCall k :: rest =>
    !(decide (k < count) && decide (t h ≠ 0)) && noCalls count t h rest
  | .dynCall k :: rest =>
    !(decide (0 ≤ t h) && decide ((t h).toNat < count) && decide (t (h + k) ≠ 0))
      && noCalls count t h rest

private theorem tape_add_bound {t : Tape} {h d v : Int} (hb : ∀ a, t a ≤ v) (hd : d ≤ 1) :
    ∀ a, (t.add h d) a ≤ v + 1 := by
  intro a
  by_cases e : a = h
  · subst a
    have := hb h
    simp
    omega
  · have := hb a
    simp [Tape.add, e]
    omega

theorem steps_of_noCalls {procs : List Body} {body : Body} {t : Tape} {h v : Int}
    (hform : ∀ i ∈ body, i.sourceForm)
    (ht : ∀ a, t a ≤ v)
    (hnc : noCalls procs.length t h body = true) :
    ∃ c : Config, Steps procs ⟨t, h, body⟩ c ∧ c.pending = [] ∧
      ∀ a, c.tape a ≤ v + (body.length : Int) := by
  induction body generalizing t h v with
  | nil => exact ⟨_, .refl _ _, rfl, by simpa using ht⟩
  | cons i rest ih =>
    have hfr : ∀ j ∈ rest, j.sourceForm := fun j hj => hform j (List.mem_cons_of_mem _ hj)
    have hfi := hform i (List.mem_cons_self)
    have lift {t' : Tape} {h' v' : Int}
        (hs : Steps procs ⟨t, h, i :: rest⟩ ⟨t', h', rest⟩)
        (ht' : ∀ a, t' a ≤ v')
        (hv' : v' ≤ v + 1)
        (hnc' : noCalls procs.length t' h' rest = true) :
        ∃ c : Config, Steps procs ⟨t, h, i :: rest⟩ c ∧ c.pending = [] ∧
          ∀ a, c.tape a ≤ v + ((i :: rest).length : Int) := by
      obtain ⟨c, hs', hhalt, hb⟩ := ih hfr ht' hnc'
      exact ⟨c, hs.trans hs', hhalt, fun a => by have := hb a; simp; omega⟩
    cases i with
    | add d =>
      have hd : d ≤ 1 := by rcases hfi with h | h <;> subst d <;> decide
      exact lift (Steps.add_step t h d rest) (tape_add_bound ht hd) (by omega) hnc
    | move d =>
      exact lift (Steps.move_step t h d rest) ht (by omega) hnc
    | schedMove k =>
      exact lift (Steps.schedMove_step t h k rest) ht (by omega) hnc
    | staticCall k =>
      simp [noCalls] at hnc
      obtain ⟨hn, hr⟩ := hnc
      have hn' (hk : k < procs.length) : t h = 0 :=
        hn.resolve_left (by omega)
      have hs : Steps procs ⟨t, h, .staticCall k :: rest⟩ ⟨t, h, rest⟩ := by
        by_cases hk : k < procs.length
        · exact Steps.staticCall_skip_zero t h k rest (hn' hk)
        · apply Steps.single
          have hg : getProc? procs k = none := by simp [getProc?, Nat.le_of_not_gt hk]
          by_cases hz : t h = 0 <;> simp [step, hz, hg]
      exact lift hs ht (by omega) hr
    | dynCall k =>
      simp [noCalls] at hnc
      obtain ⟨hn, hr⟩ := hnc
      have hn' (hge : 0 ≤ t h) (hk : (t h).toNat < procs.length) : t (h + k) = 0 := by
        apply hn.resolve_left
        omega
      have hs : Steps procs ⟨t, h, .dynCall k :: rest⟩ ⟨t, h + k, .schedMove k :: rest⟩ := by
        by_cases hge : 0 ≤ t h
        · by_cases hk : (t h).toNat < procs.length
          · exact Steps.dynCall_skip_zero t h k rest (hn' hge hk)
          · apply Steps.single
            have hg : getProc? procs (t h).toNat = none := by
              simp [getProc?, Nat.le_of_not_gt hk]
            by_cases hz : t (h + k) = 0 <;> simp [step, hz, hge, hg]
        · apply Steps.single
          by_cases hz : t (h + k) = 0 <;> simp [step, hz, hge]
      have hret := Steps.schedMove_step (procs := procs) t (h + k) k rest
      have heq : h + (k : Int) - k = h := by omega
      rw [heq] at hret
      exact lift (hs.trans hret) ht (by omega) hr

theorem zeroHaltsWith_le_of_noCalls {procs : List Body} {body : Body} {out : Int}
    (hget : getProc? procs 0 = some body) (hform : ∀ i ∈ body, i.sourceForm)
    (hno : noCalls procs.length Tape.zero 0 body = true) (hh : ZeroHaltsWith procs out) :
    out ≤ body.length := by
  obtain ⟨c, hsteps, hhalt, hb⟩ := steps_of_noCalls hform (v := 0) (by simp [Tape.zero]) hno
  obtain ⟨c', ⟨n', hsteps'⟩, hhalt', hout⟩ := hh
  obtain ⟨n, hn⟩ := hsteps
  simp only [hget, Option.getD_some] at hsteps'
  obtain ⟨_, rfl⟩ := StepN.halted_unique_steps hn hhalt hsteps' hhalt'
  rw [← hout]
  simpa using hb c.head


private def callKind : Instr → Nat
  | .staticCall _ => 1
  | .dynCall _ => 2
  | _ => 0

/-- Adjacent calls can occur when a dynamic call is followed by a static call. -/
def callAdjacent (i j : Instr) : Prop :=
  callKind i = 0 ∨ callKind j = 0 ∨ (callKind i = 2 ∧ callKind j = 1)

instance (i j : Instr) : Decidable (callAdjacent i j) := by
  unfold callAdjacent
  infer_instance

private theorem callAdjacent_of_sourceAdjacent {i j : Instr} (h : i.sourceAdjacent j) :
    callAdjacent i j := by
  cases i <;> cases j <;> simp_all [Instr.sourceAdjacent, callAdjacent, callKind]

private theorem allAdjacent_callAdjacent {b : Body} (h : allAdjacent Instr.sourceAdjacent b) :
    allAdjacent callAdjacent b := by
  induction b with
  | nil => trivial
  | cons i b ih =>
    exact ⟨fun _ hhead => callAdjacent_of_sourceAdjacent (h.1 _ hhead), ih h.2⟩

private theorem pruneBody_head_call {count : Nat} {b : Body} {i : Instr}
    (h : allAdjacent callAdjacent b)
    (hi : callKind i ≠ 0) (hh : (pruneBody count b).head? = some i) :
    b.head? = some i := by
  cases b with
  | nil => simp [pruneBody] at hh
  | cons j rest =>
    cases j with
    | staticCall k =>
      by_cases hk : k < count
      · simpa [pruneBody, hk] using hh
      · have hr (m : Instr) (hm : rest.head? = some m) : callKind m = 0 := by
          have := h.1 m hm
          simpa [callAdjacent, callKind] using this
        cases rest with
        | nil => simp [pruneBody, hk] at hh
        | cons m tail =>
          have hm := hr m rfl
          cases m <;> simp [callKind] at hm
          all_goals
            simp [pruneBody, hk] at hh
            subst i
            exact False.elim (hi rfl)
    | add d => simpa [pruneBody] using hh
    | move d => simpa [pruneBody] using hh
    | dynCall k => simpa [pruneBody] using hh
    | schedMove k => simpa [pruneBody] using hh

theorem pruneBody_callAdjacent {count : Nat} {b : Body} (h : allAdjacent callAdjacent b) :
    allAdjacent callAdjacent (pruneBody count b) := by
  induction b with
  | nil => trivial
  | cons i b ih =>
    have htail := ih h.2
    have hc (j : Instr) (hh : (pruneBody count b).head? = some j) : callAdjacent i j := by
      by_cases h0 : callKind j = 0
      · exact Or.inr (Or.inl h0)
      · exact h.1 j (pruneBody_head_call h.2 h0 hh)
    cases i with
    | staticCall k =>
      by_cases hk : k < count
      · rw [show pruneBody count (.staticCall k :: b) = .staticCall k :: pruneBody count b by
          simp [pruneBody, hk]]
        exact ⟨hc, htail⟩
      · simpa only [pruneBody, List.filter_cons, hk, decide_false, Bool.false_eq_true, ite_false]
          using htail
    | add d => exact And.intro hc htail
    | move d => exact And.intro hc htail
    | dynCall k => exact And.intro hc htail
    | schedMove k => exact And.intro hc htail

private theorem pruneBody_properties {count : Nat} {b : Body}
    (hform : ∀ i ∈ b, i.sourceForm) :
    ∀ i ∈ pruneBody count b, i.sourceForm ∧
      (match i with | .staticCall k => k < count | _ => True) := by
  intro i hi
  have ⟨hm, hk⟩ := List.mem_filter.mp hi
  refine ⟨hform i hm, ?_⟩
  cases i <;> simp_all

theorem prune_properties {p : List Body}
    (hform : ∀ b ∈ p, ∀ i ∈ b, i.sourceForm)
    (hadj : ∀ b ∈ p, allAdjacent Instr.sourceAdjacent b) :
    ∀ b ∈ prune p, allAdjacent callAdjacent b ∧
      ∀ i ∈ b, i.sourceForm ∧ (match i with | .staticCall k => k < p.length | _ => True) := by
  intro b hb
  obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hb
  exact ⟨pruneBody_callAdjacent (allAdjacent_callAdjacent (hadj original horiginal)),
    pruneBody_properties (hform original horiginal)⟩

end Promo.UpperMulti
