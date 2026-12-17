import Promo.Cascade

/-!
# Affine iteration with a left-hand selector

Procedure 1 is `-#`, then `a` pluses, then `<+@->`, then `b` pluses. The
left cell acts as a selector. A positive left cell makes `@` skip the call
because the incremented selector is at least 2 and the program has two
procedures. In this mode a guarded call multiplies by `a + b`. A zero left
cell makes `@` invoke procedure 1, now in the multiplying mode. The left
cell is restored after either operation.
-/

namespace Promo.Selector

open Steps

private def gate : Body := [.move (-1), .add 1, .dynCall 1, .add (-1), .move 1]

def body (a b : Nat) : Body :=
  .add (-1) :: .staticCall 1 ::
    (List.replicate a (.add 1) ++ gate ++ List.replicate b (.add 1))

/-- A guarded call with selector zero applies this affine recurrence. -/
def output (a b : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => (a + b) * (output a b x + a) + b

theorem output_geom (a b n : Nat) :
    output a b n = Cascade.geom (a + b) n * ((a + b) * a + b) := by
  induction n with
  | zero => simp [output, Cascade.geom]
  | succ n ih =>
    rw [output, ih]
    have h : Cascade.geom (a + b) (n + 1) = 1 + (a + b) * Cascade.geom (a + b) n := by
      rw [Nat.add_comm n 1, Cascade.geom_add]
      simp [Cascade.geom]
    let c := (a + b) * a + b
    change (a + b) * (Cascade.geom (a + b) n * c + a) + b = Cascade.geom (a + b) (n + 1) * c
    calc
      _ = (a + b) * (Cascade.geom (a + b) n * c) + c := by rw [Nat.mul_add, Nat.add_assoc]
      _ = _ := by rw [h, Nat.add_mul 1, Nat.one_mul, Nat.mul_assoc, Nat.add_comm]

/-- Execute `<+@->` by transferring a guarded static-call proof to the dynamic
    call at the preceding cell, then restoring the selector and head. -/
private theorem run_gate {procs : List Body} {t : Tape} {h v : Int} {k : Nat}
    (sel : (t.add (h - 1) 1) (h - 1) = (k : Int))
    (run : Steps procs ⟨t.add (h - 1) 1, h, [.staticCall k]⟩
      ⟨(t.add (h - 1) 1).set h v, h, []⟩) (rest : Body) :
    Steps procs ⟨t, h, gate ++ rest⟩ ⟨t.set h v, h, rest⟩ := by
  let t' := t.add (h - 1) 1
  let u := t'.set h v
  let ret := .schedMove 1 :: .add (-1) :: .move 1 :: rest
  change t' (h - 1) = (k : Int) at sel
  have same : step procs ⟨t', h - 1, .dynCall 1 :: .add (-1) :: .move 1 :: rest⟩ =
      step procs ⟨t', h, .staticCall k :: ret⟩ := by
    simp [step, sel, ret]
  have enter : Steps procs ⟨t', h - 1, .dynCall 1 :: .add (-1) :: .move 1 :: rest⟩
      ⟨u, h, ret⟩ := by
    obtain ⟨_, hs⟩ := Steps.frame_nil ret run
    change StepN procs _ ⟨t', h, .staticCall k :: ret⟩ ⟨u, h, ret⟩ at hs
    generalize he : (⟨t', h, .staticCall k :: ret⟩ : Config) = start at hs
    cases hs with
    | refl =>
      have impossible := congrArg Config.pending he
      simp [ret] at impossible
    | tail step₁ steps =>
      subst start
      exact ⟨_, .tail (same.trans step₁) steps⟩
  simp only [gate, List.cons_append, List.nil_append]
  apply Steps.trans (move_step t h (-1) _)
  rw [show h + (-1) = h - 1 by omega]
  apply Steps.trans (add_step t (h - 1) 1 _)
  apply Steps.trans enter
  apply Steps.trans (schedMove_step u h 1 _)
  apply Steps.trans (add_step u (h - 1) (-1) _)
  have restored : u.add (h - 1) (-1) = t.set h v := by
    funext j
    by_cases hj : j = h - 1
    · subst j
      simp [u, t', show h - 1 ≠ h by omega] <;> omega
    · by_cases hh : j = h
      · subst j
        simp [u, hj]
      · simp [u, t', hj, hh]
  rw [restored]
  simpa only [Int.natCast_one, Int.sub_add_cancel] using
    (move_step (procs := procs) (t.set h v) (h - 1) 1 rest)

/-- The recursive calls down to zero run with the original selector. Each
    return adds `a`, invokes the temporarily selected procedure, and adds `b`. -/
private theorem run_rec {procs : List Body} {a b s : Nat} {f g : Nat → Nat}
    (hp : getProc? procs 1 = some (body a b))
    (zero : f 0 = 0) (succ : ∀ x, f (x + 1) = g (f x + a) + b)
    (selected : ∀ (t : Tape) (h : Int) (x : Nat), t h = (x : Int) →
      t (h - 1) = ((s + 1 : Nat) : Int) →
      Steps procs ⟨t, h, [.staticCall (s + 1)]⟩ ⟨t.set h (g x : Int), h, []⟩)
    (x : Nat) (t : Tape) (h : Int) (hx : t h = (x : Int))
    (hs : t (h - 1) = (s : Int)) (rest : Body) :
    Steps procs ⟨t, h, .staticCall 1 :: rest⟩ ⟨t.set h (f x : Int), h, rest⟩ := by
  induction x generalizing t rest with
  | zero =>
    have ht : t.set h (f 0 : Int) = t := by rw [zero, ← hx]; exact Tape.set_eq_self t h
    rw [ht]
    exact staticCall_skip_zero t h 1 rest hx
  | succ x ih =>
    have hleft : h - 1 ≠ h := by omega
    let u := (t.add h (-1)).set h (f x : Int)
    let v := u.add h (a : Int)
    have hv : v h = ((f x + a : Nat) : Int) := by simp [v, u]
    have hvleft : v (h - 1) = (s : Int) := by simp [v, u, hleft, hs]
    have hdec : t.add h (-1) h = (x : Int) := by simp [hx] <;> omega
    apply Steps.trans (staticCall_enter t h 1 _ rest (by omega) hp)
    simp only [body, List.cons_append, List.append_assoc]
    apply Steps.trans (add_step t h (-1) _)
    apply Steps.trans (ih (t.add h (-1)) hdec (by simp [hleft, hs]) _)
    apply Steps.trans (add_ones procs a u h _)
    have hcall := selected (v.add (h - 1) 1) h (f x + a)
      (by simp [show h ≠ h - 1 by omega, hv]) (by simp [hvleft])
    apply Steps.trans (run_gate (by simp [hvleft]) hcall _)
    have hadd := add_ones procs b (v.set h (g (f x + a) : Int)) h rest
    have heq : (v.set h (g (f x + a) : Int)).add h (b : Int) = t.set h (f (x + 1) : Int) := by
      simp only [v, u, Tape.add_eq_set, Tape.set_self, Tape.set_set_self, succ, Int.natCast_add]
    rwa [heq] at hadd

/-- With a positive left selector and exactly two procedures, the dynamic
    call has no target. Procedure 1 multiplies by `a + b`. -/
theorem run_positive (main : Body) (a b s x : Nat) {t : Tape} {h : Int}
    (hx : t h = (x : Int)) (hs : t (h - 1) = (s : Int)) (pos : 0 < s) (rest : Body) :
    Steps [main, body a b] ⟨t, h, .staticCall 1 :: rest⟩
      ⟨t.set h (((a + b) * x : Nat) : Int), h, rest⟩ := by
  refine run_rec (f := ((a + b) * ·)) (g := id) rfl (Nat.mul_zero _) ?_ ?_ x t h hx hs rest
  · intro y
    simp only [Nat.mul_succ, id]
    omega
  · intro tape head y hy _
    have absent : getProc? [main, body a b] (s + 1) = none :=
      List.getElem?_eq_none (by simp; omega)
    change Steps _ ⟨tape, head, [.staticCall (s + 1)]⟩ ⟨tape.set head (y : Int), head, []⟩
    rw [← hy, Tape.set_eq_self]
    exact Steps.single (by by_cases hz : tape head = 0 <;> simp [step, hz, absent])

/-- With left selector zero, each return invokes procedure 1 in multiplying
    mode, yielding `output a b x`. -/
theorem run_zero (main : Body) (a b x : Nat) {t : Tape} {h : Int}
    (hx : t h = (x : Int)) (hs : t (h - 1) = 0) (rest : Body) :
    Steps [main, body a b] ⟨t, h, .staticCall 1 :: rest⟩
      ⟨t.set h (output a b x : Int), h, rest⟩ := by
  exact run_rec (s := 0) (f := output a b) (g := ((a + b) * ·)) rfl rfl (fun _ => rfl)
    (fun _ _ y hy hsel => run_positive main a b 1 y hy hsel (by decide) []) x t h hx hs rest

private def calls : Nat → Body
  | 0 => []
  | n + 1 => .add 1 :: .staticCall 1 :: calls n

private def callOutput (a b : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => callOutput a b n (output a b (x + 1))

private theorem run_calls (main : Body) (a b n x : Nat) {t : Tape} {h : Int}
    (hx : t h = (x : Int)) (hs : t (h - 1) = 0) :
    Steps [main, body a b] ⟨t, h, calls n⟩
      ⟨t.set h (callOutput a b n x : Int), h, []⟩ := by
  induction n generalizing t x with
  | zero =>
    simp only [calls, callOutput, ← hx, Tape.set_eq_self]
    exact Steps.refl _ _
  | succ n ih =>
    have hleft : h - 1 ≠ h := by omega
    have hx' : t.add h 1 h = ((x + 1 : Nat) : Int) := by simp [hx]
    simp only [calls, callOutput]
    apply Steps.trans (add_step t h 1 _)
    apply Steps.trans (run_zero main a b (x + 1) hx' (by simp [hleft, hs]) _)
    simpa only [Tape.add_eq_set, Tape.set_set_self] using
      (ih (output a b (x + 1)) (t := (t.add h 1).set h (output a b (x + 1) : Int))
        (by simp) (by simp [hleft, hs]))

theorem exact_16 : ExactWitness 16 265716 := by
  let main := calls 2
  refine ⟨"+#+#+--#+++<+@->", rfl, rfl, ⟨⟨Tape.zero.set 0 265716, 0, []⟩, ?_, rfl, by simp⟩⟩
  change Steps [main, body 3 0] ⟨Tape.zero, 0, calls 2⟩ _
  exact run_calls main 3 0 2 0 rfl rfl

theorem exact_17_compact : ExactWitness 17 2391483 := by
  let main := .add 1 :: calls 2
  have hv : (callOutput 0 3 2 1 : Int) = 2391483 := rfl
  refine ⟨"++#+#+--#<+@->+++", rfl, rfl, ⟨⟨Tape.zero.set 0 2391483, 0, []⟩, ?_, rfl, by simp⟩⟩
  change Steps [main, body 0 3] ⟨Tape.zero, 0, main⟩ _
  apply Steps.trans (add_step Tape.zero 0 1 _)
  simpa only [Tape.add_eq_set, Tape.set_set_self, hv] using
    (run_calls main 0 3 2 1 (t := Tape.zero.add 0 1) (h := 0) rfl rfl)

theorem exact_18_compact : ExactWitness 18 ((2 : Int) ^ 256 - 2) := by
  let main := .add 1 :: calls 3
  have hv : (callOutput 0 2 3 1 : Int) = (2 : Int) ^ 256 - 2 := by
    have hs : callOutput 0 2 3 1 = output 0 2 255 := rfl
    rw [hs, output_geom, Cascade.geom_two]
    decide
  refine ⟨"++#+#+#+--#<+@->++", rfl, rfl,
    ⟨⟨Tape.zero.set 0 ((2 : Int) ^ 256 - 2), 0, []⟩, ?_, rfl, by simp⟩⟩
  change Steps [main, body 0 2] ⟨Tape.zero, 0, main⟩ _
  apply Steps.trans (add_step Tape.zero 0 1 _)
  simpa only [Tape.add_eq_set, Tape.set_set_self, hv] using
    (run_calls main 0 2 3 1 (t := Tape.zero.add 0 1) (h := 0) rfl rfl)

end Promo.Selector
