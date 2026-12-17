import Promo.UpperSearch.EightCycles
import Promo.UpperSearch.LaterCycles
import Promo.UpperCounter
import Promo.UpperWalk

namespace Promo.UpperSearch

open SmallUpper (NoHalt)

def nineCycles : List Body :=
  eightCycles ++ laterCycleBodies ++
    [parseBody (filterSymbols "<@@@@+<@-"), parseBody (filterSymbols "<@@@@-<@+"),
     parseBody (filterSymbols ">++<@-@<@"), parseBody (filterSymbols ">--<@+@<@")]

theorem nineCycles_noHalt {b : Body} (hb : b ∈ nineCycles) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  simp only [nineCycles, List.mem_append] at hb
  rcases hb with (he | hl) | h
  · intro n e hr
    exact eightCycles_noHalt he hr
  · intro n e hr
    exact laterCycleBodies_noHalt hl hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> intro n e hr
    · exact UpperWalk.plus_noHalt hr
    · exact UpperWalk.minus_noHalt hr
    · exact UpperCounter.noHalt_pos hr
    · exact UpperCounter.noHalt_neg hr

end Promo.UpperSearch
