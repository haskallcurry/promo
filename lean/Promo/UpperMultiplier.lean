import Promo.UpperMulti
import Promo.SmallUpper

namespace Promo.UpperMulti

open SmallUpper (NoHalt noHalt_of_invariant)

private def signed (positive : Bool) (x : Int) : Int :=
  if positive then x else -x

@[simp] private theorem signed_zero (positive : Bool) : signed positive 0 = 0 := by
  cases positive <;> rfl

@[simp] private theorem signed_twice (positive : Bool) (x : Int) :
    signed positive (signed positive x) = x := by
  cases positive <;> simp [signed]

@[simp] private theorem signed_eq_zero (positive : Bool) (x : Int) :
    signed positive x = 0 ↔ x = 0 := by
  cases positive <;> simp [signed]

private theorem signed_add (positive : Bool) (x y : Int) :
    signed positive (x + y) = signed positive x + signed positive y := by
  cases positive <;> simp [signed, Int.neg_add]

private def stationaryMain (positive callLast : Bool) : Body :=
  let bump := Instr.add (signed positive 1)
  if callLast then [bump, .staticCall 1, .move (-1), .dynCall 1]
  else [.staticCall 1, bump, .move (-1), .dynCall 1]

/-- The entry procedure keeps calling itself if its stationary static call preserves
its tape invariant and takes a nonzero guard to a nonzero value. -/
private theorem noHalt_stationary {positive callLast : Bool} {body : Body}
    (good : Tape → Prop) (hblank : good Tape.zero)
    (hleft : ∀ t, good t → t (-1) = 0)
    (hsign : ∀ t, good t → 0 ≤ signed positive (t 0))
    (hadd : ∀ t, good t → good (t.add 0 (signed positive 1)))
    (hstatic : ∀ t, good t → ∃ t',
      Steps [stationaryMain positive callLast, body] ⟨t, 0, [.staticCall 1]⟩ ⟨t', 0, []⟩ ∧
      good t' ∧ (t 0 ≠ 0 → t' 0 ≠ 0)) :
    NoHalt [stationaryMain positive callLast, body] ⟨Tape.zero, 0, stationaryMain positive callLast⟩ := by
  let main := stationaryMain positive callLast
  let I (c : Config) : Prop := c.head = 0 ∧ good c.tape ∧ ∃ rest, c.pending = main ++ rest
  refine @noHalt_of_invariant [main, body] I ?_ _ ⟨rfl, hblank, [], List.append_nil _ |>.symm⟩
  rintro ⟨t, h, pending⟩ ⟨hh, ht, rest, hp⟩
  change h = 0 at hh
  change pending = main ++ rest at hp
  subst h pending
  let tail := .move (-1) :: .dynCall 1 :: rest
  let bump := signed positive 1
  have hnonzero (u : Tape) (hu : good u) : (u.add 0 bump) 0 ≠ 0 := by
    have hs := hsign u hu
    have he : signed positive ((u.add 0 bump) 0) = signed positive (u 0) + 1 := by
      simp [bump, signed_add]
    intro hz
    rw [hz, signed_zero] at he
    omega
  obtain ⟨u, ⟨n, hprefix⟩, hu, hnz⟩ : ∃ u,
      Steps [main, body] ⟨t, 0, main ++ rest⟩ ⟨u, 0, tail⟩ ∧ good u ∧ u 0 ≠ 0 := by
    cases callLast with
    | false =>
      obtain ⟨u, hs, hu, _⟩ := hstatic t ht
      refine ⟨u.add 0 bump, ?_, hadd u hu, hnonzero u hu⟩
      exact (hs.frame_nil (.add bump :: tail)).trans (Steps.add_step u 0 bump tail)
    | true =>
      obtain ⟨u, hs, hu, hnon⟩ := hstatic (t.add 0 bump) (hadd t ht)
      refine ⟨u, ?_, hu, hnon (hnonzero t ht)⟩
      exact (Steps.add_step t 0 bump (.staticCall 1 :: tail)).trans (hs.frame_nil tail)
  have he : StepN [main, body] 2 ⟨u, 0, tail⟩ ⟨u, 0, main ++ .schedMove 1 :: rest⟩ := by
    refine .tail (c2 := ⟨u, -1, .dynCall 1 :: rest⟩) rfl (.single ?_)
    simp [step, hleft u hu, hnz, getProc?]
  exact ⟨n + 1, _, hprefix.trans he, rfl, hu, _, rfl⟩

private def scalarBody (positive : Bool) (mul before afterDec afterInc : Nat) : Body :=
  List.replicate before (.dynCall 1) ++
    (.add (signed positive (-1)) :: List.replicate afterDec (.dynCall 1) ++
      (.staticCall 1 :: (List.replicate mul (.add (signed positive 1)) ++
        List.replicate afterInc (.dynCall 1))))

private theorem blankCalls (procs : List Body) (n : Nat) (t : Tape) (h : Int) (rest : Body)
    (hz : t (h + 1) = 0) :
    Steps procs ⟨t, h, List.replicate n (.dynCall 1) ++ rest⟩ ⟨t, h, rest⟩ := by
  induction n with
  | zero => exact Steps.refl _ _
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    have he : h + (1 : Nat) - (1 : Nat) = h := by omega
    refine (Steps.dynCall_skip_zero t h 1 _ hz).trans (Steps.trans ?_ ih)
    simpa only [he] using Steps.schedMove_step (procs := procs) t (h + (1 : Nat)) 1
      (List.replicate n (.dynCall 1) ++ rest)

private theorem signedAdds (p : List Body) (positive : Bool) (n : Nat) (t : Tape) (h : Int)
    (rest : Body) :
    Steps p ⟨t, h, List.replicate n (.add (signed positive 1)) ++ rest⟩
      ⟨t.add h (signed positive n), h, rest⟩ := by
  cases positive with
  | false => simpa [signed] using Steps.sub_ones p n t h rest
  | true => simpa [signed] using Steps.add_ones p n t h rest

/-- A signed scalar multiplier may have dynamic calls at the main cell if the
right neighbor is blank. Its recursive call consumes one unit of the signed input. -/
private theorem scalarSteps (main : Body) (positive : Bool) (mul before afterDec afterInc : Nat)
    (x : Nat) (t : Tape) (h : Int) (hx : t h = signed positive x) (hb : t (h + 1) = 0) :
    Steps [main, scalarBody positive mul before afterDec afterInc] ⟨t, h, [.staticCall 1]⟩
      ⟨t.set h (signed positive ((mul * x : Nat) : Int)), h, []⟩ := by
  let body := scalarBody positive mul before afterDec afterInc
  induction x generalizing t with
  | zero =>
    have hz : t h = 0 := by simpa using hx
    have ht : t.set h 0 = t := by rw [← hz, Tape.set_eq_self]
    simpa [ht] using Steps.staticCall_skip_zero (procs := [main, body]) t h 1 [] hz
  | succ x ih =>
    let ret : Body := List.replicate mul (.add (signed positive 1)) ++ List.replicate afterInc (.dynCall 1)
    let preCall : Body := .staticCall 1 :: ret
    let dec := signed positive (-1)
    let v := t.add h dec
    let mid := v.set h (signed positive ((mul * x : Nat) : Int))
    have hnz : t h ≠ 0 := by
      intro hz
      rw [hx, signed_eq_zero] at hz
      omega
    have henter := Steps.staticCall_enter (procs := [main, body]) t h 1 body [] hnz rfl
    simp only [List.append_nil] at henter
    have hbefore : Steps [main, body] ⟨t, h, body⟩
        ⟨t, h, .add dec :: List.replicate afterDec (.dynCall 1) ++ preCall⟩ := by
      simpa only [body, scalarBody, dec, preCall, ret] using
        blankCalls [main, body] before t h (.add dec :: List.replicate afterDec (.dynCall 1) ++ preCall) hb
    have hdec := Steps.add_step (procs := [main, body]) t h dec
      (List.replicate afterDec (.dynCall 1) ++ preCall)
    have hv : v (h + 1) = 0 := (Tape.add_other _ (by omega) _).trans hb
    have hx' : v h = signed positive x := by
      simp only [v, Tape.add_self, hx, dec, ← signed_add, Int.natCast_succ]
      congr 1 <;> omega
    have hrec : Steps [main, body] ⟨v, h, preCall⟩ ⟨mid, h, ret⟩ := (ih v hx' hv).frame_nil ret
    have hafterDec := blankCalls [main, body] afterDec v h preCall hv
    have hs := henter.trans (hbefore.trans (hdec.trans (hafterDec.trans hrec)))
    have ht : mid.add h (signed positive mul) = t.set h (signed positive ((mul * (x + 1) : Nat) : Int)) := by
      rw [Tape.add_eq_set, show mid = (t.set h (signed positive ((mul * x : Nat) : Int))) by
        simp [mid, v, Tape.add_eq_set, Tape.set_set_self], Tape.set_set_self]
      simp [Nat.mul_succ, Int.natCast_add, signed_add]
    have hfinal := hs.trans (signedAdds [main, body] positive mul mid h (List.replicate afterInc (.dynCall 1)))
    rw [ht] at hfinal
    exact hfinal.trans (by
      simpa using blankCalls [main, body] afterInc _ h [] ((Tape.set_other _ (by omega) _).trans hb))

private theorem noHalt_scalar (positive callLast : Bool) (mul before afterDec afterInc : Nat) :
    NoHalt [stationaryMain positive callLast, scalarBody positive (mul + 1) before afterDec afterInc]
      ⟨Tape.zero, 0, stationaryMain positive callLast⟩ := by
  let good (t : Tape) : Prop := (∀ a ≠ 0, t a = 0) ∧ 0 ≤ signed positive (t 0)
  refine @noHalt_stationary positive callLast (scalarBody positive (mul + 1) before afterDec afterInc)
    good (by simp [good, Tape.zero]) (fun t ht => ht.1 _ (by decide))
    (fun t ht => ht.2) ?_ ?_
  · intro t ht
    refine ⟨fun a ha => (Tape.add_other _ ha _).trans (ht.1 a ha), ?_⟩
    change 0 ≤ signed positive ((t.add 0 (signed positive 1)) 0)
    rw [Tape.add_self, signed_add, signed_twice]
    exact Int.le_trans ht.2 (by omega)
  · intro t ht
    let x := (signed positive (t 0)).toNat
    have hx : t 0 = signed positive (x : Int) := by simp [x, Int.toNat_of_nonneg ht.2]
    let u := t.set 0 (signed positive (((mul + 1) * x : Nat) : Int))
    have hu : good u := ⟨fun a ha => (Tape.set_other _ ha _).trans (ht.1 a ha), by
      simp only [u, Tape.set_self, signed_twice]
      omega⟩
    refine ⟨u, scalarSteps _ positive (mul + 1) before afterDec afterInc x t 0 hx (ht.1 1 (by decide)),
      hu, ?_⟩
    intro hnz
    have hpos : 0 < x := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [hx, h] at hnz
    intro hz
    have hm := Nat.mul_pos (Nat.succ_pos mul) hpos
    have hzero : (↑((mul + 1) * x : Nat) : Int) = 0 :=
      (signed_eq_zero positive _).mp ((Tape.set_self t 0 _).symm.trans hz)
    exact (Nat.ne_of_gt hm) (Int.ofNat.inj hzero)

private def movingBody (positive : Bool) : Body :=
  [.move 1, .staticCall 1, .add (signed positive 1), .move (-1)]

/-- The guarded call terminates if its rightward walk encounters a blank cell.
Only cells between the initial head and that blank cell can change. -/
private theorem movingSteps (main : Body) (positive : Bool) (n : Nat) (t : Tape) (h : Int)
    (hz : t (h + (n : Int)) = 0) :
    ∃ t', Steps [main, movingBody positive] ⟨t, h, [.staticCall 1]⟩ ⟨t', h, []⟩ ∧
      ∀ a, a ≤ h ∨ h + (n : Int) < a → t' a = t a := by
  induction n generalizing h with
  | zero =>
    exact ⟨t, Steps.staticCall_skip_zero t h 1 [] (by simpa using hz), fun _ _ => rfl⟩
  | succ n ih =>
    by_cases h0 : t h = 0
    · exact ⟨t, Steps.staticCall_skip_zero t h 1 [] h0, fun _ _ => rfl⟩
    · have heq : h + 1 + (n : Int) = h + ((n + 1 : Nat) : Int) := by omega
      obtain ⟨u, hsteps, hsame⟩ := ih (h + 1) (by rwa [heq])
      let procs := [main, movingBody positive]
      let bump := signed positive 1
      let v := u.add (h + 1) bump
      have he := Steps.staticCall_enter (procs := procs) t h 1 (movingBody positive) [] h0 rfl
      have hm := Steps.move_step (procs := procs) t h 1 [.staticCall 1, .add bump, .move (-1)]
      have hr := hsteps.frame_nil [.add bump, .move (-1)]
      have ha := Steps.add_step (procs := procs) u (h + 1) bump [.move (-1)]
      have hf : Steps procs ⟨v, h + 1, [.move (-1)]⟩ ⟨v, h, []⟩ := by
        simpa [show h + 1 + (-1) = h by omega] using
          Steps.move_step (procs := procs) v (h + 1) (-1) []
      have he' : Steps procs ⟨t, h, [.staticCall 1]⟩
          ⟨t, h, [.move 1, .staticCall 1, .add bump, .move (-1)]⟩ := by
        simpa only [List.append_nil, movingBody, bump] using he
      refine ⟨v, he'.trans (hm.trans (hr.trans (ha.trans hf))), ?_⟩
      intro a houtside
      rcases houtside with hleft | hright
      · exact (Tape.add_other _ (by omega) _).trans (hsame a (.inl (by omega)))
      · exact (Tape.add_other _ (by omega) _).trans (hsame a (.inr (by omega)))

private theorem noHalt_moving (positive callLast positiveRight : Bool) :
    NoHalt [stationaryMain positive callLast, movingBody positiveRight]
      ⟨Tape.zero, 0, stationaryMain positive callLast⟩ := by
  let good (t : Tape) : Prop := t (-1) = 0 ∧ 0 ≤ signed positive (t 0) ∧
    ∃ n : Nat, ∀ a > (n : Int), t a = 0
  refine @noHalt_stationary positive callLast (movingBody positiveRight) good
    ⟨rfl, by simp [Tape.zero], 0, fun _ _ => rfl⟩ (fun t ht => ht.1) (fun t ht => ht.2.1) ?_ ?_
  · intro t ⟨hl, hs, n, hb⟩
    refine ⟨(Tape.add_other _ (by decide) _).trans hl, ?_, n, ?_⟩
    · rw [Tape.add_self, signed_add, signed_twice]
      omega
    · intro a ha
      exact (Tape.add_other _ (by omega) _).trans (hb a ha)
  · intro t ⟨hl, hs, n, hb⟩
    obtain ⟨u, hstep, hsame⟩ := movingSteps (stationaryMain positive callLast) positiveRight
      (n + 1) t 0 (hb _ (by omega))
    refine ⟨u, hstep, ⟨(hsame _ (.inl (by decide))).trans hl, ?_, n + 1, ?_⟩, ?_⟩
    · rwa [hsame 0 (.inl (by decide))]
    · intro a ha
      exact (hsame a (.inr (by omega))).trans (hb a (by omega))
    · rw [hsame 0 (.inl (by decide))]
      exact id

private def scalarShapes : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

/-- Recognize stationary entry procedures whose static calls preserve the sign of
nonzero guards and leave the entry procedure's selector blank. -/
def checkMultiplier : List Body → Bool
  | [main, body] => [false, true].any fun positive => [false, true].any fun callLast =>
    decide (main = stationaryMain positive callLast) &&
      (scalarShapes.any (fun (mul, before, afterDec, afterInc) =>
        decide (body = scalarBody positive (mul + 1) before afterDec afterInc)) ||
      [false, true].any (fun positiveRight => decide (body = movingBody positiveRight)))
  | _ => false

theorem checkMultiplier_sound {procs : List Body} {out : Int}
    (h : checkMultiplier procs = true) (hh : ZeroHaltsWith procs out) : False := by
  fun_cases checkMultiplier procs
  · rename_i main body
    simp only [checkMultiplier, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨positive, _, callLast, _, rfl, hs | hm⟩ := h
    · obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
      obtain ⟨⟨mul, before, afterDec, afterInc⟩, _, rfl⟩ := hs
      exact noHalt_scalar positive callLast mul before afterDec afterInc hn hp
    · obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
      obtain ⟨positiveRight, _, rfl⟩ := hm
      exact noHalt_moving positive callLast positiveRight hn hp
  · simp [checkMultiplier] at h

end Promo.UpperMulti
