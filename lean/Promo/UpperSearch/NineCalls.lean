import Promo.UpperMultiReflect
import Promo.UpperSearch.Fast
import Promo.UpperSearch.NineCycles
import Promo.UpperSearch.Slices

namespace Promo.UpperSearch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree checkedNineCalls :
  singleProcedureSlice 9 9 nineCycles 1 5 9 geometryOrNonpositive true using 7

end Promo.UpperSearch
