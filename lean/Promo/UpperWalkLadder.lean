import Promo.SmallUpper

namespace Promo.UpperWalkLadder

open SmallUpper (NoHalt)

private def finish (d : Int) : Body :=
  [.add (-d), .move 1, .move 1]

private def afterFirst (d : Int) : Body :=
  [.add d, .move (-1), .dynCall 1] ++ finish d

private def body (d : Int) : Body :=
  [.move (-1), .dynCall 3] ++ afterFirst d

private theorem dynCall_skip (b rest : Body) (t : Tape) (h : Int) (n : Nat)
    (hskip : t h ≠ 0 ∨ t (h + (n : Int)) = 0) :
    step [b] ⟨t, h, .dynCall n :: rest⟩ =
      some ⟨t, h + (n : Int), .schedMove n :: rest⟩ := by
  by_cases hg : t (h + (n : Int)) = 0
  · simp [step, hg]
  · have hs : t h ≠ 0 := hskip.resolve_right hg
    by_cases hn : 0 ≤ t h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (t h).toNat ≠ 0 by omega)
      simp [step, hg, hn, hk, getProc?]
    · simp [step, hg, hn]

private theorem enterFirst (d x : Int) (t : Tape)
    (hselector : t (x - 1) = 0) (hguard : t (x + 2) ≠ 0) :
    Steps [body d] ⟨t, x, body d⟩
      ⟨t, x + 2, body d ++ .schedMove 3 :: afterFirst d⟩ := by
  apply Steps.trans (c2 := ⟨t, x - 1, .dynCall 3 :: afterFirst d⟩)
  · exact Steps.single (by simp [body, step, Int.sub_eq_add_neg])
  · apply Steps.single
    have hh : x - 1 + (3 : Int) = x + 2 := by omega
    simp [step, hh, hselector, hguard, getProc?]

private theorem skipFirst (d x : Int) (t : Tape)
    (hskip : t (x - 1) ≠ 0 ∨ t (x + 2) = 0) :
    Steps [body d] ⟨t, x, body d⟩ ⟨t, x - 1, afterFirst d⟩ := by
  apply Steps.trans (c2 := ⟨t, x - 1, .dynCall 3 :: afterFirst d⟩)
  · exact Steps.single (by simp [body, step, Int.sub_eq_add_neg])
  · have hh : x - 1 + ((3 : Nat) : Int) = x + 2 := by omega
    apply Steps.trans (c2 := ⟨t, x + 2, .schedMove 3 :: afterFirst d⟩)
    · apply Steps.single
      rw [← hh]
      exact dynCall_skip (body d) (afterFirst d) t (x - 1) 3 (by rwa [hh])
    · exact Steps.single (by simp [step]; omega)

private theorem beforeSecond (d x : Int) (t : Tape) :
    Steps [body d] ⟨t, x - 1, afterFirst d⟩
      ⟨t.add (x - 1) d, x - 2, .dynCall 1 :: finish d⟩ := by
  apply Steps.trans (c2 := ⟨t.add (x - 1) d, x - 1, .move (-1) :: .dynCall 1 :: finish d⟩)
  · exact Steps.single rfl
  · exact Steps.single (by simp [step]; omega)

private theorem enterSecond (d x : Int) (t : Tape)
    (hselector : t (x - 2) = 0) (hguard : t (x - 1) + d ≠ 0) :
    Steps [body d] ⟨t, x - 1, afterFirst d⟩
      ⟨t.add (x - 1) d, x - 1, body d ++ .schedMove 1 :: finish d⟩ := by
  apply (beforeSecond d x t).trans
  apply Steps.single
  have ha : x - 2 ≠ x - 1 := by omega
  have hb : x - 2 + (1 : Int) = x - 1 := by omega
  simp [step, ha, hb, hselector, hguard, getProc?]

private theorem skipSecond (d x : Int) (t : Tape) (hselector : t (x - 2) ≠ 0) :
    Steps [body d] ⟨t, x - 1, afterFirst d⟩
      ⟨(t.add (x - 1) d).add (x - 2) (-d), x, []⟩ := by
  let t' := t.add (x - 1) d
  let t'' := t'.add (x - 2) (-d)
  have he : x - 2 ≠ x - 1 := by omega
  have hh : x - 2 + ((1 : Nat) : Int) = x - 1 := by omega
  apply (beforeSecond d x t).trans
  apply Steps.trans (c2 := ⟨t', x - 1, .schedMove 1 :: finish d⟩)
  · apply Steps.single
    have hs : t' (x - 2) ≠ 0 := by simpa [t', he] using hselector
    have hstep := dynCall_skip (body d) (finish d) t' (x - 2) 1 (Or.inl hs)
    rw [hh] at hstep
    exact hstep
  · apply Steps.trans (c2 := ⟨t', x - 2, finish d⟩)
    · exact Steps.single (by simp [step]; omega)
    · apply Steps.trans (c2 := ⟨t'', x - 2, [.move 1, .move 1]⟩)
      · exact Steps.single rfl
      · apply Steps.trans (c2 := ⟨t'', x - 1, [.move 1]⟩)
        · exact Steps.single (by simp [step]; omega)
        · apply Steps.single
          change step [body d] ⟨t'', x - 1, [.move 1]⟩ = some ⟨t'', x, []⟩
          simp [step]

private def rung (r : Int) (n : Nat) : Int :=
  r - 2 * (n : Int)

private def flipStripe (t : Tape) (d low top : Int) : Tape :=
  fun a => if low ≤ a ∧ a < top then t a + (if a % 2 = top % 2 then -d else d)
    else t a

private theorem flipStripe_outside (t : Tape) (d low top a : Int) (ha : a < low ∨ top ≤ a) :
    flipStripe t d low top a = t a := by
  simp [flipStripe, show ¬ (low ≤ a ∧ a < top) by omega]

private theorem flipStripe_empty (t : Tape) (d r : Int) :
    flipStripe t d r r = t := by
  funext a
  exact flipStripe_outside t d r r a (by omega)

private theorem flipStripe_extend (t : Tape) (d h r : Int) (hh : h ≤ r)
    (hparity : h % 2 = r % 2) :
    ((flipStripe t d h r).add (h - 1) d).add (h - 2) (-d) =
      flipStripe t d (h - 2) r := by
  funext a
  by_cases h₁ : a = h - 1
  · subst a
    have hne : h - 1 ≠ h - 2 := by omega
    have hlt : h - 1 < r := by omega
    have hpar : (h - 1) % 2 ≠ r % 2 := by omega
    simp [hne, flipStripe, show h - 2 ≤ h - 1 by omega, hlt, hpar, show ¬ h ≤ h - 1 by omega]
  · by_cases h₂ : a = h - 2
    · subst a
      have hne : h - 2 ≠ h - 1 := by omega
      have hlt : h - 2 < r := by omega
      have hpar : (h - 2) % 2 = r % 2 := by omega
      simp [hne, flipStripe, hlt, hpar, show ¬ h ≤ h - 2 by omega]
    · have hzone : (h ≤ a ∧ a < r) ↔ (h - 2 ≤ a ∧ a < r) := by omega
      simp [h₁, h₂, flipStripe, hzone]

/-- At each rung the first call reaches the next one toward the top. On return,
    the rung clears its neighbor two cells to the left and writes to the
    intervening cell. The head finishes at the original rung. -/
private theorem climb (d r : Int) (t : Tape) (N : Nat)
    (hd : d ≠ 0) (hskip : t (r - 1) ≠ 0 ∨ t (r + 2) = 0)
    (hzero : ∀ i : Nat, 0 < i → i ≤ N → t (rung r i - 1) = 0)
    (hguard : ∀ i : Nat, i < N → t (rung r i) ≠ 0)
    (hstripe : ∀ i : Nat, i < N → t (rung r i - 2) = d)
    (i : Nat) (hi : i < N) :
    Steps [body d] ⟨t, rung r i, body d⟩ ⟨flipStripe t d (rung r i - 2) r, rung r i, []⟩ := by
  induction i with
  | zero =>
    have hb : rung r 0 = r := by simp [rung]
    rw [hb]
    have hnz : t (r - 2) ≠ 0 := by
      have he := hstripe 0 hi
      rw [hb] at he
      simp [he, hd]
    have h := (skipFirst d r t hskip).trans (skipSecond d r t hnz)
    have hs := flipStripe_extend t d r r (by omega) rfl
    rw [flipStripe_empty] at hs
    simpa only [hs] using h
  | succ i ih =>
    let x := rung r (i + 1)
    have hrel : rung r i = x + 2 := by simp [x, rung]; omega
    have hr : x ≤ r := by simp [x, rung]; omega
    have hpar : x % 2 = r % 2 := by simp [x, rung]
    have hselector : t (x - 1) = 0 := hzero _ (by omega) (by omega)
    have htarget : t (x + 2) ≠ 0 := hrel ▸ hguard i (by omega)
    have h := enterFirst d x t hselector htarget
    have hf := Steps.frame_nil (.schedMove 3 :: afterFirst d) (ih (by omega))
    rw [hrel, show x + 2 - 2 = x by omega] at hf
    let tf := flipStripe t d x r
    have hs : Steps [body d] ⟨tf, x + 2, .schedMove 3 :: afterFirst d⟩
        ⟨tf, x - 1, afterFirst d⟩ := Steps.single (by simp [step]; omega)
    have hnz : tf (x - 2) ≠ 0 := by
      change flipStripe t d x r (x - 2) ≠ 0
      rw [flipStripe_outside t d x r (x - 2) (by omega), hstripe (i + 1) hi]
      exact hd
    have he := (h.trans hf).trans (hs.trans (skipSecond d x tf hnz))
    simpa only [tf, flipStripe_extend t d x r hr hpar] using he

/-- The two cells at the top stay nonzero. Below them, an alternating stripe
    begins at the head and all cells farther to the left are blank. -/
private structure Shape (d x : Int) (t : Tape) : Prop where
  frontier : x ≤ -3
  anchor : t (-1) = d
  second : t (-2) ≠ 0 ∧ (0 < t (-2) ↔ 0 < d)
  stripe : ∀ a ≤ -3, t a = if x ≤ a ∧ a % 2 = x % 2 then d else 0
  blank : ∀ a, 0 ≤ a → t a = 0

private theorem nextShape {d x r : Int} {t : Tape}
    (ht : Shape d x t) (hr : r = -2 ∨ r = -1) (hpar : x % 2 = r % 2) :
    Shape d (x - 1) ((flipStripe t d x r).add (x - 1) d) := by
  let t' := flipStripe t d x r
  have hx := ht.frontier
  have hrmin : -2 ≤ r := by omega
  have hrmax : r ≤ -1 := by omega
  have houtside (a : Int) (h : a < x ∨ r ≤ a) : t' a = t a :=
    flipStripe_outside t d x r a h
  have hblank (a : Int) (h : a < x) : t a = 0 := by
    rw [ht.stripe a (by omega), ite_eq_right (by omega)]
  constructor
  · omega
  · change t'.add (x - 1) d (-1) = d
    rw [Tape.add_other t' (by omega), houtside (-1) (by omega), ht.anchor]
  · change t'.add (x - 1) d (-2) ≠ 0 ∧ (0 < t'.add (x - 1) d (-2) ↔ 0 < d)
    rw [Tape.add_other t' (by omega)]
    rcases hr with rfl | rfl
    · rw [houtside (-2) (by omega)]
      exact ht.second
    · have h' : t' (-2) = t (-2) + d := by
        simp [t', flipStripe, show x ≤ -2 by omega]
      rw [h']
      obtain ⟨hnz, hsign⟩ := ht.second
      by_cases hp : 0 < d
      · have htpos := hsign.mpr hp
        omega
      · have htneg : ¬ 0 < t (-2) := fun h => hp (hsign.mp h)
        omega
  · intro a ha
    change t'.add (x - 1) d a = if x - 1 ≤ a ∧ a % 2 = (x - 1) % 2 then d else 0
    by_cases hfront : a = x - 1
    · subst a
      rw [Tape.add_self, houtside (x - 1) (by omega), hblank _ (by omega)]
      simp
    · rw [Tape.add_other t' hfront]
      by_cases hold : a < x
      · rw [houtside a (Or.inl hold), hblank a hold, ite_eq_right (by omega)]
      · have hxa : x ≤ a := by omega
        have har : a < r := by omega
        have hnew : x - 1 ≤ a := by omega
        have hmod : a % 2 = (x - 1) % 2 ↔ ¬ a % 2 = x % 2 := by omega
        have hdiff : x % 2 ≠ (x - 1) % 2 := by omega
        by_cases hp : a % 2 = x % 2 <;>
          simp [t', flipStripe, hxa, har, hnew, hmod, hdiff, ← hpar, ht.stripe a ha, hp] <;> omega
  · intro a ha
    change t'.add (x - 1) d a = 0
    rw [Tape.add_other t' (by omega), houtside a (by omega), ht.blank a ha]

private theorem frontierSteps {d x : Int} {t : Tape} (hd : d ≠ 0) (ht : Shape d x t) :
    ∃ t', Steps [body d] ⟨t, x, body d⟩
      ⟨t', x - 1, body d ++ .schedMove 1 :: finish d⟩ ∧ Shape d (x - 1) t' := by
  let r := if x % 2 = 0 then -2 else -1
  have hr : r = -2 ∨ r = -1 := by
    dsimp [r]
    split <;> simp
  have hpar : x % 2 = r % 2 := by
    dsimp [r]
    split <;> omega
  have hx := ht.frontier
  have hrmin : -2 ≤ r := by omega
  have hrmax : r ≤ -1 := by omega
  let N := ((r - x) / 2).toNat
  have hN : 0 < N := by dsimp [N]; omega
  have hNr : rung r N = x := by dsimp [N, rung]; omega
  have hskip : t (r - 1) ≠ 0 ∨ t (r + 2) = 0 :=
    Or.inr (ht.blank _ (by omega))
  have hzero (i : Nat) (hi : 0 < i) (hbound : i ≤ N) : t (rung r i - 1) = 0 := by
    have ha : rung r i - 1 ≤ -3 := by dsimp [rung]; omega
    rw [ht.stripe _ ha, ite_eq_right]
    dsimp [rung]
    omega
  have hguard (i : Nat) (hi : i < N) : t (rung r i) ≠ 0 := by
    cases i with
    | zero =>
      have he : rung r 0 = r := by simp [rung]
      rw [he]
      rcases hr with hr' | hr'
      · simpa only [hr'] using ht.second.1
      · simpa only [hr', ht.anchor] using hd
    | succ i =>
      have ha : rung r (i + 1) ≤ -3 := by dsimp [rung]; omega
      have hb : x ≤ rung r (i + 1) := by dsimp [rung] at hNr ⊢; omega
      have hp : rung r (i + 1) % 2 = x % 2 := by simp [rung, hpar]
      simpa [ht.stripe _ ha, hb, hp] using hd
  have hstripe (i : Nat) (hi : i < N) : t (rung r i - 2) = d := by
    have ha : rung r i - 2 ≤ -3 := by dsimp [rung]; omega
    have hb : x ≤ rung r i - 2 := by dsimp [rung] at hNr ⊢; omega
    have hp : (rung r i - 2) % 2 = x % 2 := by simp [rung, hpar]
    simp [ht.stripe _ ha, hb, hp]
  let i := N - 1
  have hi : i < N := by dsimp [i]; omega
  have hri : rung r i = x + 2 := by dsimp [rung, i] at hNr ⊢; omega
  let tf := flipStripe t d x r
  have hs₁ := enterFirst d x t (by simpa only [hNr] using hzero N hN (Nat.le_refl _))
    (hri ▸ hguard i hi)
  have hs₂ := Steps.frame_nil (.schedMove 3 :: afterFirst d)
    (climb d r t N hd hskip hzero hguard hstripe i hi)
  rw [hri, show x + 2 - 2 = x by omega] at hs₂
  have hs₃ : Steps [body d] ⟨tf, x + 2, .schedMove 3 :: afterFirst d⟩
      ⟨tf, x - 1, afterFirst d⟩ := Steps.single (by simp [step]; omega)
  have hblank (a : Int) (ha : a < x) : tf a = 0 := by
    change flipStripe t d x r a = 0
    rw [flipStripe_outside t d x r a (Or.inl ha), ht.stripe a (by omega), ite_eq_right (by omega)]
  have hs₄ := enterSecond d x tf (hblank _ (by omega)) (by simp [hblank (x - 1) (by omega), hd])
  exact ⟨_, ((hs₁.trans hs₂).trans hs₃).trans hs₄, nextShape ht hr hpar⟩

private theorem startSteps (d : Int) (hd : d ≠ 0) :
    ∃ t tail, Steps [body d] ⟨Tape.zero, 0, body d⟩
      ⟨t, -3, body d ++ tail⟩ ∧ Shape d (-3) t := by
  let t₁ := Tape.zero.add (-1) d
  let t₂ := t₁.add (-2) d
  let t₃ := t₂.add (-3) d
  let tail := .schedMove 1 :: finish d
  have hs₁ : Steps [body d] ⟨Tape.zero, 0, body d⟩ ⟨t₁, -1, body d ++ tail⟩ :=
    (skipFirst d 0 Tape.zero (Or.inr rfl)).trans (enterSecond d 0 Tape.zero rfl (by simpa [Tape.zero]))
  have hs₂ : Steps [body d] ⟨t₁, -1, body d⟩ ⟨t₂, -2, body d ++ tail⟩ :=
    (skipFirst d (-1) t₁ (Or.inr (by simp [t₁, Tape.zero]))).trans
      (enterSecond d (-1) t₁ (by simp [t₁, Tape.zero])
        (by simpa [t₁, Tape.zero]))
  have hs₃ : Steps [body d] ⟨t₂, -2, body d⟩ ⟨t₃, -3, body d ++ tail⟩ :=
    (skipFirst d (-2) t₂ (Or.inr (by simp [t₂, t₁, Tape.add, Tape.zero]))).trans
      (enterSecond d (-2) t₂ (by simp [t₂, t₁, Tape.add, Tape.zero])
        (by simpa [t₂, t₁, Tape.add, Tape.zero]))
  refine ⟨t₃, (tail ++ tail) ++ tail, ?_, ?_⟩
  · simpa only [List.append_assoc] using (hs₁.trans (hs₂.frame tail)).trans (hs₃.frame (tail ++ tail))
  · constructor
    · omega
    · simp [t₃, t₂, t₁, Tape.add, Tape.zero]
    · simp [t₃, t₂, t₁, Tape.add, Tape.zero, hd]
    · intro a ha
      by_cases he : a = -3
      · simp [he, t₃, t₂, t₁, Tape.add, Tape.zero]
      · simp [t₃, t₂, t₁, Tape.add, Tape.zero, he,
          show a ≠ -1 by omega, show a ≠ -2 by omega, show ¬ -3 ≤ a by omega]
    · intro a ha
      simp [t₃, t₂, t₁, Tape.add, Tape.zero,
        show a ≠ -1 by omega, show a ≠ -2 by omega, show a ≠ -3 by omega]

private theorem steps_positive {p : List Body} {c e : Config}
    (h : Steps p c e) (hne : c.head ≠ e.head) : ∃ k, StepN p (k + 1) c e := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    cases hk
    exact (hne rfl).elim
  | succ k => exact ⟨k, hk⟩

private theorem noHalt (d : Int) (hd : d ≠ 0) :
    NoHalt [body d] ⟨Tape.zero, 0, body d⟩ := by
  let entry : Config := ⟨Tape.zero, 0, body d⟩
  let inv (c : Config) : Prop :=
    c = entry ∨ ∃ t x pending, c = ⟨t, x, body d ++ pending⟩ ∧ Shape d x t
  apply SmallUpper.noHalt_of_invariant inv
  · intro c hc
    rcases hc with rfl | ⟨t, x, pending, rfl, ht⟩
    · obtain ⟨t, pending, hs, ht⟩ := startSteps d hd
      obtain ⟨k, hk⟩ := steps_positive hs (by change (0 : Int) ≠ -3; decide)
      exact ⟨k, _, hk, Or.inr ⟨t, -3, pending, rfl, ht⟩⟩
    · obtain ⟨t', hs, ht'⟩ := frontierSteps hd ht
      have hs' := hs.frame pending
      obtain ⟨k, hk⟩ := steps_positive hs' (by dsimp; omega)
      exact ⟨k, _, hk, Or.inr ⟨t', x - 1, (.schedMove 1 :: finish d) ++ pending,
        by simp [List.append_assoc], ht'⟩⟩
  · exact Or.inl rfl

/-- The signed staircase keeps reentering the procedure one cell to the left. -/
def bodies : List Body := [body 1, body (-1)]

theorem noHalt_of_mem {b : Body} (hb : b ∈ bodies) : NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  simp only [bodies, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> intro n e hrun
  · exact noHalt 1 (by decide) hrun
  · exact noHalt (-1) (by decide) hrun

end Promo.UpperWalkLadder
