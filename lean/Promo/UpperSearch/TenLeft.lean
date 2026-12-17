import Promo.UpperMultiReflect
import Promo.UpperSearch.Fast
import Promo.UpperSearch.TenCycles
import Promo.UpperSearch.Slices

namespace Promo.UpperSearch

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree checkedTenLeft :
  singleProcedureSlice 10 11 tenCycles 2 14 7 geometryOrNonpositive true using 7

end Promo.UpperSearch
