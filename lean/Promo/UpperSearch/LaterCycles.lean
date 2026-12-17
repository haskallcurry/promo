import Promo.SmallUpper

namespace Promo.UpperSearch

open SmallUpper (NoHalt checkDivergesAt checkDivergesAt_sound)

private def laterCycles : List (String × Nat × Nat) :=
  [("++<@@@-<@>", 62, 62),
   ("+@@+<-<@->", 134, 18),
   ("+@@@-<-<@>", 154, 104),
   ("<@@@++<@->", 57, 50),
   ("<@@@+<@+>>", 50, 16),
   ("<@@@@+<@->", 71, 52),
   (">+@<<-<@>", 151, 9),
   (">+@<<-<@>-", 156, 9),
   (">+@<<-<@>@", 161, 9),
   (">+@<<-@<@>", 181, 11),
   (">@++<@-<@>", 100, 11),
   (">@+<+<-<@>", 130, 54),
   (">@+<-<+<@>", 98, 44),
   (">@+<@-<@>-", 56, 10),
   (">@+@<@-<@>", 52, 12),
   (">@<+<-<@+>", 71, 141),
   ("@>+@<<-<@>", 185, 11),
   ("@>@+<@-<@>", 52, 12)]

private def cycleBody (entry : String × Nat × Nat) : Body :=
  parseBody (filterSymbols entry.1)

def laterCycleBodies : List Body :=
  laterCycles.map cycleBody

private def checkCycle (entry : String × Nat × Nat) : Bool :=
  let b := cycleBody entry
  checkDivergesAt [b] entry.2.2 entry.2.1 ⟨[], 0, b⟩

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem laterCycles_checked : laterCycles.all checkCycle = true := by
  simp only [laterCycles, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat constructor <;> decide +kernel

theorem laterCycleBodies_noHalt {b : Body} (hb : b ∈ laterCycleBodies) :
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hb
  intro n d hr
  exact checkDivergesAt_sound (List.all_eq_true.mp laterCycles_checked entry he) hr

end Promo.UpperSearch
