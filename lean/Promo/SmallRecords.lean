import Promo.Shortcuts

namespace Promo.Bounds

open Steps (iterAffine)

private def recordMain : Body :=
  [.staticCall 1, .add 1, .add 1, .staticCall 1]

private def recordProc (m : Nat) : Body :=
  .add (-1) :: .move (-1) :: .dynCall 1 :: .add 1 :: .move 1 :: .staticCall 1 ::
    List.replicate m (.add 1)

private def recordProcs (m : Nat) : List Body :=
  [recordMain, recordProc m]

/-- The two cells used by these witnesses, with the selector immediately left of the output. -/
private def recordTape (selector value : Nat) : Tape :=
  fun addr => if addr = 0 then value else if addr = -1 then selector else 0

@[simp] private theorem recordTape_value (selector value : Nat) :
    recordTape selector value 0 = (value : Int) := by
  simp [recordTape]

@[simp] private theorem recordTape_selector (selector value : Nat) :
    recordTape selector value (-1) = (selector : Int) := by
  simp [recordTape]

private theorem recordTape_succ_ne_zero (selector value : Nat) :
    recordTape selector (value + 1) 0 ≠ 0 := by
  simp only [recordTape_value]
  omega

private theorem recordTape_add_value (selector value newValue : Nat) (delta : Int)
    (h : (value : Int) + delta = newValue) :
    (recordTape selector value).add 0 delta = recordTape selector newValue := by
  funext addr
  by_cases ha : addr = 0
  · subst addr
    simpa using h
  · simp [recordTape, Tape.add, ha]

private theorem recordTape_add_selector (selector value : Nat) :
    (recordTape selector value).add (-1) 1 = recordTape (selector + 1) value := by
  funext addr
  by_cases ha : addr = -1
  · subst addr
    simp
  · simp [recordTape, Tape.add, ha]

private theorem decrement_and_move {m : Nat} (selector value : Nat) (rest : Body) :
    Steps (recordProcs m)
      ⟨recordTape selector (value + 1), 0, .add (-1) :: .move (-1) :: rest⟩
      ⟨recordTape selector value, -1, rest⟩ := by
  apply Steps.trans (Steps.add_step _ 0 (-1) _)
  rw [recordTape_add_value selector (value + 1) value (-1) (by omega)]
  exact Steps.move_step _ 0 (-1) _

private theorem increment_selector_and_move {m : Nat} (selector value : Nat) (rest : Body) :
    Steps (recordProcs m) ⟨recordTape selector value, -1, .add 1 :: .move 1 :: rest⟩
      ⟨recordTape (selector + 1) value, 0, rest⟩ := by
  apply Steps.trans (Steps.add_step _ (-1) 1 _)
  rw [recordTape_add_selector]
  exact Steps.move_step _ (-1) 1 _

private theorem add_to_value {m : Nat} (selector value count : Nat) (rest : Body) :
    Steps (recordProcs m) ⟨recordTape selector value, 0, List.replicate count (.add 1) ++ rest⟩
      ⟨recordTape selector (value + count), 0, rest⟩ := by
  have h := Steps.add_ones (recordProcs m) count (recordTape selector value) 0 rest
  rw [recordTape_add_value selector value (value + count) count (by omega)] at h
  exact h

/-- Once the selector is at least two, each recursive frame increments the
selector and contributes `m` to the output. -/
private theorem multiply_after_dispatch (m selector value : Nat) (hselector : 2 ≤ selector)
    (rest : Body) :
    Steps (recordProcs m) ⟨recordTape selector value, 0, .staticCall 1 :: rest⟩
      ⟨recordTape (selector + value) (m * value), 0, rest⟩ := by
  induction value generalizing selector rest with
  | zero =>
    simpa using Steps.staticCall_skip_zero (procs := recordProcs m)
      (recordTape selector 0) 0 1 rest (by simp)
  | succ value ih =>
    have hget : getProc? (recordProcs m) selector = none := by
      apply List.getElem?_eq_none
      exact hselector
    apply Steps.trans (Steps.staticCall_enter _ 0 1 (recordProc m) rest
      (recordTape_succ_ne_zero selector value) rfl)
    simp only [recordProc, List.cons_append]
    apply Steps.trans (decrement_and_move selector value _)
    apply Steps.trans (Steps.dynCall_skip_absent _ (-1) 1 selector _ (by simp) hget)
    apply Steps.trans (Steps.schedMove_step _ 0 1 _)
    apply Steps.trans (increment_selector_and_move selector value _)
    apply Steps.trans (ih (selector + 1) (by omega) _)
    rw [Nat.mul_succ, show selector + (value + 1) = selector + 1 + value by omega]
    exact add_to_value _ _ m rest

/-- The return code increments the selector before multiplying, then adds `m`. -/
private theorem finish_frame (m selector value : Nat) (hselector : 1 ≤ selector)
    (rest : Body) :
    Steps (recordProcs m)
      ⟨recordTape selector value, -1,
        .add 1 :: .move 1 :: .staticCall 1 :: List.replicate m (.add 1) ++ rest⟩
      ⟨recordTape (selector + 1 + value) (m * (value + 1)), 0, rest⟩ := by
  apply Steps.trans (increment_selector_and_move selector value _)
  apply Steps.trans (multiply_after_dispatch m (selector + 1) value (by omega) _)
  rw [Nat.mul_succ]
  exact add_to_value _ _ m rest

private def selectorAfterDispatch (m : Nat) : Nat → Nat
  | 0 => 1
  | value + 1 => selectorAfterDispatch m value + 1 + iterAffine m value

private theorem selectorAfterDispatch_pos (m value : Nat) :
    1 ≤ selectorAfterDispatch m value := by
  cases value with
  | zero => exact Nat.le_refl 1
  | succ value => simp only [selectorAfterDispatch]; omega

/-- Dynamic dispatch on selector one recurses down to zero, then each return
applies one affine iteration to the output. -/
private theorem dispatch_from_one (m value : Nat) (rest : Body) :
    Steps (recordProcs m) ⟨recordTape 1 value, -1, .dynCall 1 :: rest⟩
      ⟨recordTape (selectorAfterDispatch m value) (iterAffine m value), -1, rest⟩ := by
  induction value generalizing rest with
  | zero =>
    exact (Steps.dynCall_skip_zero _ (-1) 1 rest (by decide)).trans
      (Steps.schedMove_step _ 0 1 rest)
  | succ value ih =>
    apply Steps.trans (Steps.dynCall_enter _ (-1) 1 1 (recordProc m) rest
      (by simp) (recordTape_succ_ne_zero 1 value) rfl)
    simp only [recordProc, List.cons_append]
    apply Steps.trans (decrement_and_move 1 value _)
    apply Steps.trans (ih _)
    apply Steps.trans (finish_frame m _ _ (selectorAfterDispatch_pos m value) _)
    exact Steps.schedMove_step _ 0 1 rest

private theorem static_with_selector_one (m value : Nat) (rest : Body) :
    Steps (recordProcs m) ⟨recordTape 1 value, 0, .staticCall 1 :: rest⟩
      ⟨recordTape (selectorAfterDispatch m value) (iterAffine m value), 0, rest⟩ := by
  cases value with
  | zero =>
    exact Steps.staticCall_skip_zero _ 0 1 rest (by simp)
  | succ value =>
    apply Steps.trans (Steps.staticCall_enter _ 0 1 (recordProc m) rest
      (recordTape_succ_ne_zero 1 value) rfl)
    simp only [recordProc, List.cons_append]
    apply Steps.trans (decrement_and_move 1 value _)
    apply Steps.trans (dispatch_from_one m value _)
    exact finish_frame m _ _ (selectorAfterDispatch_pos m value) rest

/-- The leading static call of the inner main starts with one in the output
cell. Its decrement makes the target cell zero, skipping the dynamic call. -/
private theorem initialize_selector (m : Nat) (rest : Body) :
    Steps (recordProcs m) ⟨recordTape 0 1, 0, .staticCall 1 :: rest⟩
      ⟨recordTape 1 m, 0, rest⟩ := by
  apply Steps.trans (Steps.staticCall_enter _ 0 1 (recordProc m) rest (by decide) rfl)
  simp only [recordProc, List.cons_append]
  apply Steps.trans (decrement_and_move 0 0 _)
  apply Steps.trans (Steps.dynCall_skip_zero _ (-1) 1 _ (by decide))
  apply Steps.trans (Steps.schedMove_step _ 0 1 _)
  apply Steps.trans (increment_selector_and_move 0 0 _)
  apply Steps.trans (Steps.staticCall_skip_zero _ 0 1 _ (by simp))
  simpa only [Nat.zero_add] using add_to_value (m := m) 1 0 m rest

private theorem inner_main (m : Nat) (rest : Body) :
    Steps (recordProcs m) ⟨recordTape 0 1, 0, recordMain ++ rest⟩
      ⟨recordTape (selectorAfterDispatch m (m + 2)) (iterAffine m (m + 2)), 0, rest⟩ := by
  simp only [recordMain, List.cons_append, List.nil_append]
  apply Steps.trans (initialize_selector m _)
  apply Steps.trans (add_to_value 1 m 2 _)
  exact static_with_selector_one m (m + 2) rest

/-- The outer main skips its leading static call, then enters the secondary
procedure with output two. Its dynamic call enters the inner main at output one. -/
private theorem halts_record {m : Nat} {src : String}
    (hdec : decode src = ⟨false, recordProcs m⟩) :
    HaltsWith src 0 ((iterAffine m (m + 3) : Nat) : Int) := by
  unfold HaltsWith
  rw [hdec]
  refine ⟨⟨recordTape (selectorAfterDispatch m (m + 3)) (iterAffine m (m + 3)), 0, []⟩,
    ?_, rfl, by simp⟩
  change Steps (recordProcs m) ⟨Tape.zero, 0, recordMain⟩ _
  have hzero : Tape.zero = recordTape 0 0 := by
    funext addr
    simp [Tape.zero, recordTape]
  rw [hzero]
  unfold recordMain
  apply Steps.trans (Steps.staticCall_skip_zero _ 0 1 _ (by simp))
  apply Steps.trans (add_to_value 0 0 2 _)
  apply Steps.trans (Steps.staticCall_enter _ 0 1 (recordProc m) [] (by decide) rfl)
  simp only [recordProc, List.append_nil]
  apply Steps.trans (decrement_and_move 0 1 _)
  apply Steps.trans (Steps.dynCall_enter _ (-1) 1 0 recordMain _ (by simp) (by decide) rfl)
  apply Steps.trans (inner_main m _)
  apply Steps.trans (Steps.schedMove_step _ 0 1 _)
  have hret := finish_frame m (selectorAfterDispatch m (m + 2)) (iterAffine m (m + 2))
    (selectorAfterDispatch_pos m (m + 2)) []
  have hselector : selectorAfterDispatch m (m + 3) =
      selectorAfterDispatch m (m + 2) + 1 + iterAffine m (m + 2) := rfl
  have hvalue : iterAffine m (m + 3) = m * (iterAffine m (m + 2) + 1) := rfl
  rw [hselector, hvalue]
  have hhead : (0 : Int) - (1 : Nat) = -1 := rfl
  simpa only [List.append_nil, hhead] using hret

theorem exact_15_record : ExactWitness 15 1092 :=
  ⟨"#++#+--<@+>#+++", by decide, by decide, halts_record (m := 3) (by decide)⟩

theorem exact_16_intermediate : ExactWitness 16 21844 :=
  ⟨"#++#+--<@+>#++++", by decide, by decide, halts_record (m := 4) (by decide)⟩

end Promo.Bounds
