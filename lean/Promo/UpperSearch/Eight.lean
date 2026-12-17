import Promo.UpperMultiReflect
import Promo.UpperSearch.EightCycles
import Promo.UpperSearch.Words

namespace Promo.UpperSearch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree checkedEight : singleProcedureTree 8 8 eightCycles using 7

theorem upper_single_body_at_eight {body : Body} {z : Int}
    (hcost : bodySourceCost body ≤ 8) (hform : ∀ i ∈ body, i.sourceForm)
    (hadj : allAdjacent Instr.callAdjacent body) (hh : HaltsBlank body z) : z ≤ 8 :=
  checkSingleProcedure_body_sound (checkSingleProcedure_of_tree checkedEight)
    (fun _ hb => @eightCycles_noHalt _ hb) (by decide) hcost hform hadj hh

theorem upper_single_at_eight {src : String} {z : Int}
    (hlen : progLen src = 8) (hh : HaltsWith src 0 z)
    (hsize : (decode src).procs.length = 1) : z ≤ 8 :=
  checkSingleProcedure_sound (checkSingleProcedure_of_tree checkedEight)
    (fun _ hb => @eightCycles_noHalt _ hb) (by decide) (by omega) hh hsize

end Promo.UpperSearch
