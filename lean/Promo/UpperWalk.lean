import Promo.SmallUpper

namespace Promo.UpperWalk

open SmallUpper (NoHalt checkDivergesAt checkDivergesAt_sound)

private def body (d : Int) : Body :=
  [.move (-1), .dynCall 4, .add d, .move (-1), .dynCall 1, .add (-d)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- After six steps the body reenters at head `-1`. The next 268 steps
    reproduce the relevant half of the tape twenty cells to the left. -/
theorem plus_noHalt : NoHalt
    [[.move (-1), .dynCall 4, .add 1, .move (-1), .dynCall 1, .add (-1)]]
    ⟨Tape.zero, 0, [.move (-1), .dynCall 4, .add 1, .move (-1), .dynCall 1, .add (-1)]⟩ := by
  have h : checkDivergesAt [body 1] 268 6 ⟨[], 0, body 1⟩ = true := by
    decide +kernel
  intro n e hrun
  exact checkDivergesAt_sound h hrun

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Reversing both written signs preserves the translated execution. -/
theorem minus_noHalt : NoHalt
    [[.move (-1), .dynCall 4, .add (-1), .move (-1), .dynCall 1, .add 1]]
    ⟨Tape.zero, 0, [.move (-1), .dynCall 4, .add (-1), .move (-1), .dynCall 1, .add 1]⟩ := by
  have h : checkDivergesAt [body (-1)] 268 6 ⟨[], 0, body (-1)⟩ = true := by
    decide +kernel
  intro n e hrun
  exact checkDivergesAt_sound h hrun

/-- These prefixes give the translated cycle a different starting configuration. -/
def prefixedBodies : List Body :=
  [[.add 1] ++ body 1, [.add (-1)] ++ body (-1),
   [.dynCall 1] ++ body 1, [.dynCall 1] ++ body (-1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem prefixed_noHalt {b : Body} (hb : b ∈ prefixedBodies) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  have check (loopFuel fuel : Nat)
      (h : checkDivergesAt [b] loopFuel fuel ⟨[], 0, b⟩ = true) :
      NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
    intro n e hrun
    exact checkDivergesAt_sound h hrun
  simp only [prefixedBodies, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> intro n e hrun
  · exact check 166 166 (by decide +kernel) hrun
  · exact check 166 166 (by decide +kernel) hrun
  · exact check 360 8 (by decide +kernel) hrun
  · exact check 360 8 (by decide +kernel) hrun

end Promo.UpperWalk
