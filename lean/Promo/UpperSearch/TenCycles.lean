import Promo.UpperSearch.NineCycles
import Promo.UpperCounterShift
import Promo.UpperCounterUnwind
import Promo.UpperEven
import Promo.UpperFrontier
import Promo.UpperTwist
import Promo.UpperWalkCycles
import Promo.UpperWalkLadder

namespace Promo.UpperSearch

open SmallUpper (NoHalt)

private def counterTen (sign : Bool) : List Body :=
  [UpperCounter.body sign 3 [], UpperCounter.body sign 2 [] true,
   UpperCounter.body sign 2 [.add 1], UpperCounter.body sign 2 [.add (-1)],
   UpperCounter.body sign 2 [.move (-1)], UpperCounter.body sign 2 [.move 1],
   .dynCall 1 :: UpperCounter.body sign 2 [],
   UpperCounter.rightCallBody sign 0 2 [], UpperCounter.rightCallBody sign 1 1 [],
   UpperCounter.rightCallBody sign 2 0 [],
   UpperCounter.predecessorBody sign false, UpperCounter.predecessorBody sign true,
   UpperCounterShift.body sign,
   UpperCounterUnwind.body sign .leftSelector,
   UpperCounterUnwind.body sign .rightSelector,
   UpperCounterUnwind.body sign .earlyRightSelector]

private theorem counterTen_noHalt {b : Body} {sign : Bool} (hb : b ∈ counterTen sign) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  simp only [counterTen, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    intro n e hr
  · exact UpperCounter.noHalt sign (by decide : 0 < 3) [] (leftFirst := false) hr
  · exact UpperCounter.noHalt sign (by decide : 0 < 2) [] (leftFirst := true) hr
  · exact UpperCounter.noHalt sign (by decide : 0 < 2) [.add 1] false hr
  · exact UpperCounter.noHalt sign (by decide : 0 < 2) [.add (-1)] false hr
  · exact UpperCounter.noHalt sign (by decide : 0 < 2) [.move (-1)] false hr
  · exact UpperCounter.noHalt sign (by decide : 0 < 2) [.move 1] false hr
  · exact UpperCounter.noHalt_leading_call sign (by decide : 0 < 2) [] hr
  · exact UpperCounter.noHalt_right_call sign (by decide : 0 < 0 + 2) [] hr
  · exact UpperCounter.noHalt_right_call sign (by decide : 0 < 1 + 1) [] hr
  · exact UpperCounter.noHalt_right_call sign (by decide : 0 < 2 + 0) [] hr
  · exact UpperCounter.noHalt_predecessor sign false hr
  · exact UpperCounter.noHalt_predecessor sign true hr
  · exact UpperCounterShift.noHalt sign hr
  · exact UpperCounterUnwind.noHalt_left sign hr
  · exact UpperCounterUnwind.noHalt_right sign .rightSelector (by decide) hr
  · exact UpperCounterUnwind.noHalt_right sign .earlyRightSelector (by decide) hr

private def frontierWords : List String :=
  [">@@<+<-<@>", ">@@<-<+<@>", ">@<@+<-<@>", ">@<@-<+<@>",
   ">@<+<-<@<@", ">@<-<+<@<@", ">@+<-<+<@-", ">@-<+<-<@+",
   "+@@@-<-<@-", "-@@@+<+<@+"]

private def frontierBodies : List Body :=
  frontierWords.map (parseBody ∘ filterSymbols)

private theorem frontier_noHalt {b : Body} (hb : b ∈ frontierBodies) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  have h : frontierBodies.all UpperFrontier.checkFrontier = true := by decide
  intro n e hr
  exact UpperFrontier.checkFrontier_sound (List.all_eq_true.mp h b hb) hr

/-- Bodies requiring a longer or nonperiodic certificate than the default search. -/
def tenCycles : List Body :=
  nineCycles ++ counterTen true ++ counterTen false ++
  UpperWalk.prefixedBodies ++ UpperWalkLadder.bodies ++ UpperWalkCycles.bodies ++
  UpperTwist.bodies ++ UpperEven.bodies ++ frontierBodies

theorem tenCycles_noHalt {b : Body} (hb : b ∈ tenCycles) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  simp only [tenCycles, List.mem_append] at hb
  rcases hb with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> intro n e hr
  · exact nineCycles_noHalt h hr
  · exact counterTen_noHalt h hr
  · exact counterTen_noHalt h hr
  · exact UpperWalk.prefixed_noHalt h hr
  · exact UpperWalkLadder.noHalt_of_mem h hr
  · exact UpperWalkCycles.noHalt_of_mem h hr
  · exact UpperTwist.noHalt h hr
  · exact UpperEven.noHalt_of_mem _ h hr
  · exact frontier_noHalt h hr

end Promo.UpperSearch
