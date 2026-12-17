import Promo.UpperMultiCancelSearch
import Promo.UpperMultiTenChecks
import Promo.UpperMultiReflect

namespace Promo.UpperMulti

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree tenThree : cancelledExactTailTree 2 6 checkTenCandidate using 6
certify_tree tenFour : cancelledExactTailTree 3 4 checkTenCandidate using 4
certify_tree tenFive : cancelledExactTailTree 4 2 checkTenCandidate using 2
certify_tree tenSix : cancelledExactTailTree 5 0 checkTenCandidate using 0

end Promo.UpperMulti
