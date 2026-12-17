import Promo.SmallUpper
import Promo.UpperMulti

namespace Promo.UpperMulti

open SmallUpper

def sixMain (delta : Int) : Body := [.add delta, .staticCall 1]

private theorem noHalt_before {procs : List Body} {n : Nat} {c d : Config}
    (hrun : StepN procs n c d) (hh : NoHalt procs d) : NoHalt procs c := by
  induction hrun with
  | refl => exact hh
  | tail hs _ ih =>
    intro m e he hz
    cases he with
    | refl => simp [StepN.halting_step_none hz] at hs
    | tail hs' he =>
      rw [hs] at hs'
      cases hs'
      exact ih hh he hz

theorem noHalt_of_six_entry {delta : Int} {body : Body} (hne : delta ≠ 0)
    (hh : NoHalt [sixMain delta, body] ⟨Tape.zero.add 0 delta, 0, body⟩) :
    NoHalt [sixMain delta, body] ⟨Tape.zero, 0, sixMain delta⟩ := by
  have hr : StepN [sixMain delta, body] 2 ⟨Tape.zero, 0, sixMain delta⟩
      ⟨Tape.zero.add 0 delta, 0, body⟩ := by
    refine .tail (c2 := ⟨Tape.zero.add 0 delta, 0, [.staticCall 1]⟩) rfl (.single ?_)
    simp [step, Tape.zero, hne, getProc?]
  exact @noHalt_before _ _ _ _ hr hh

theorem noHalt_six_not_halts {delta : Int} {body : Body} {out : Int}
    (h : NoHalt [sixMain delta, body] ⟨Tape.zero, 0, sixMain delta⟩)
    (hh : ZeroHaltsWith [sixMain delta, body] out) : False := by
  obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
  exact h hn hp

end Promo.UpperMulti
