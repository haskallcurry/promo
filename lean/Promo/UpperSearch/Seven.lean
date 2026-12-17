import Promo.UpperMultiReflect
import Promo.UpperSearch.Words

namespace Promo.UpperSearch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree checkedSeven : singleProcedureTree 7 7 using 6

theorem upper_single_at_seven {src : String} {z : Int}
    (hlen : progLen src = 7) (hh : HaltsWith src 0 z)
    (hsize : (decode src).procs.length = 1) : z ≤ 7 :=
  checkSingleProcedure_sound (checkSingleProcedure_of_tree checkedSeven) (by simp)
    (by decide) (by omega) hh hsize

end Promo.UpperSearch
