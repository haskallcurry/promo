import Promo.SmallUpper

namespace Promo.UpperWalkCycles

open SmallUpper (NoHalt checkDivergesAt checkDivergesAt_sound)

private def instructions (source : String) : Body :=
  parseBody (filterSymbols source)

/-- Length-ten bodies with translated cycles reached after an initial transient. -/
def bodies : List Body :=
  [instructions ">@@+<+<-<@", instructions ">@@-<-<+<@",
   instructions ">@@<+<-<@+", instructions ">@@<-<+<@-",
   instructions ">@@<+<-<@-", instructions ">@@<-<+<@+"]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem noHalt_of_mem {b : Body} (hb : b ∈ bodies) : NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  have checked (loopFuel entryFuel : Nat)
      (h : checkDivergesAt [b] loopFuel entryFuel ⟨[], 0, b⟩ = true) :
      NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
    intro n e hrun
    exact checkDivergesAt_sound h hrun
  simp only [bodies, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> intro n e hrun
  · exact checked 54 258 (by decide +kernel) hrun
  · exact checked 54 258 (by decide +kernel) hrun
  · exact checked 206 140 (by decide +kernel) hrun
  · exact checked 206 140 (by decide +kernel) hrun
  · exact checked 246 153 (by decide +kernel) hrun
  · exact checked 246 153 (by decide +kernel) hrun

end Promo.UpperWalkCycles
