import Promo.UpperSearch.TenAdds
import Promo.UpperSearch.TenAddsTail
import Promo.UpperSearch.TenLeft
import Promo.UpperSearch.TenLeftTail
import Promo.UpperSearch.TenRight
import Promo.UpperSearch.TenRightTail
import Promo.UpperSearch.TenCallOne
import Promo.UpperSearch.TenCalls

namespace Promo.UpperSearch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedTen : checkSingleProcedure 10 11 tenCycles geometryOrNonpositive true = true :=
  checkSingleProcedure_of_slices (by decide +kernel)
    (singleProcedureSlice_append
      (singleProcedureSlice_append
        (singleProcedureSlice_append checkedTenAdds checkedTenAddsTail)
        (singleProcedureSlice_append checkedTenLeft checkedTenLeftTail))
      (singleProcedureSlice_append
        (singleProcedureSlice_append checkedTenRight checkedTenRightTail)
        (singleProcedureSlice_append checkedTenCallOne checkedTenCalls)))

theorem upper_single_at_ten {src : String} {z : Int}
    (hlen : progLen src = 10) (hh : HaltsWith src 0 z)
    (hsize : (decode src).procs.length = 1) : z ≤ 11 :=
  checkSingleProcedure_sound checkedTen
    (fun _ hb => @tenCycles_noHalt _ hb) (by decide) (by omega) hh hsize

end Promo.UpperSearch
