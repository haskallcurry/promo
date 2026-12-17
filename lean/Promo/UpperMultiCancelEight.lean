import Promo.UpperMultiCancelSingle
import Promo.UpperSearch.Eight

namespace Promo.UpperMulti

/-- A quiet tail can use the single-procedure upper bound at weight eight. -/
theorem upper_cancelled_single_at_eight {body : Body} {out : Int}
    (hcost : cancelBodyCostFrom none body ≤ 8) (hform : ∀ i ∈ body, i.sourceForm)
    (hh : ZeroHaltsWith [body] out) : out ≤ 8 :=
  checkSingleProcedure_cancelled_body_sound
    (UpperSearch.checkSingleProcedure_of_tree UpperSearch.checkedEight)
    (fun _ hb => @UpperSearch.eightCycles_noHalt _ hb) (by decide) hcost hform hh

end Promo.UpperMulti
