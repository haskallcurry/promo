import Promo.UpperMultiReflect
import Promo.UpperSearch.Words

namespace Promo.SmallUpper

open Promo.UpperSearch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree single0 : singleProcedureTree 0 0 using 0
certify_tree single1 : singleProcedureTree 1 1 using 0
certify_tree single2 : singleProcedureTree 2 2 using 0
certify_tree single3 : singleProcedureTree 3 3 using 1
certify_tree single4 : singleProcedureTree 4 4 using 3
certify_tree single5 : singleProcedureTree 5 5 using 4
certify_tree single6 : singleProcedureTree 6 6 using 5

private theorem singleSmall {n : Nat} (hn : n ≤ 6) : checkSingleProcedure n (n : Int) [] = true := by
  have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSingleProcedure_of_tree single0
  · exact checkSingleProcedure_of_tree single1
  · exact checkSingleProcedure_of_tree single2
  · exact checkSingleProcedure_of_tree single3
  · exact checkSingleProcedure_of_tree single4
  · exact checkSingleProcedure_of_tree single5
  · exact checkSingleProcedure_of_tree single6

/-- The output of a halting single-procedure source of length at most six is
    at most its retained length. -/
theorem haltsWith_single_le_length_of_length_le_six {src : String} {out : Int}
    (hlen : progLen src ≤ 6) (hh : HaltsWith src 0 out) (hcount : (decode src).procs.length = 1) :
    out ≤ (progLen src : Int) :=
  checkSingleProcedure_sound (singleSmall hlen) (by simp) (Int.le_refl _) (Nat.le_refl _) hh hcount

end Promo.SmallUpper
