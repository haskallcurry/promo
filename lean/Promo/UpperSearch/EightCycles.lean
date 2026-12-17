import Promo.SmallUpper

namespace Promo.UpperSearch

open SmallUpper (NoHalt checkDivergesAt checkDivergesAt_sound)

def eightCycles : List Body :=
  [parseBody (filterSymbols ">@<+<-<@"), parseBody (filterSymbols ">@<-<+<@")]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightCycles_noHalt {b : Body} (hb : b ∈ eightCycles) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  have checked (h : checkDivergesAt [b] 9 67 ⟨[], 0, b⟩ = true) :
      NoHalt [b] ⟨Tape.zero, 0, b⟩ := checkDivergesAt_sound h
  simp only [eightCycles, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> intro n e hr <;> exact checked (by decide +kernel) hr

end Promo.UpperSearch
