import Promo.UpperMultiCancelSearch
import Promo.UpperMultiTenChecks
import Promo.UpperMultiReflect

namespace Promo.UpperMulti

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree tenTwoEntry7 : cancelledEntryCostTree 1 8 7 checkTenCandidate using 6

end Promo.UpperMulti
