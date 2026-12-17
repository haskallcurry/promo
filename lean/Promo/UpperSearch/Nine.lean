import Promo.UpperSearch.NineAdds
import Promo.UpperSearch.NineCalls
import Promo.UpperSearch.NineLeft
import Promo.UpperSearch.NineRight

namespace Promo.UpperSearch

private theorem checkedNine : checkSingleProcedure 9 9 nineCycles geometryOrNonpositive true = true :=
  checkSingleProcedure_of_slices (by decide)
    (singleProcedureSlice_append
      (singleProcedureSlice_append
        (singleProcedureSlice_append checkedNineAdds checkedNineLeft) checkedNineRight)
      checkedNineCalls)

theorem upper_single_at_nine {src : String} {z : Int}
    (hlen : progLen src = 9) (hh : HaltsWith src 0 z)
    (hsize : (decode src).procs.length = 1) : z ≤ 9 :=
  checkSingleProcedure_sound checkedNine
    (fun _ hb => @nineCycles_noHalt _ hb) (by decide) (by omega) hh hsize

end Promo.UpperSearch
