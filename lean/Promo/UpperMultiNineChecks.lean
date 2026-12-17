import Promo.UpperMultiCancelSearch
import Promo.UpperMultiTenChecks
import Promo.UpperMultiReflect

namespace Promo.UpperMulti

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

certify_tree nineTwo : cancelledTailTree 1 7 (checkCandidate 9) using 6
certify_tree nineThree : cancelledTailTree 2 5 (checkCandidate 9) using 5
certify_tree nineFour : cancelledTailTree 3 3 (checkCandidate 9) using 2
certify_tree nineFive : cancelledTailTree 4 1 (checkCandidate 9) using 0

theorem cancelledEntryCheckNine (count total entry : Nat) (hc : 1 ≤ count)
    (ht : total + 2 * count ≤ 9) (he : entry < total) :
    (cancelledEntryCostTree count total entry (checkCandidate 9)).passes = true := by
  have hcases : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact cancelledEntryCost_of_tail_tree nineTwo (by omega) he
  · exact cancelledEntryCost_of_tail_tree nineThree (by omega) he
  · exact cancelledEntryCost_of_tail_tree nineFour (by omega) he
  · exact cancelledEntryCost_of_tail_tree nineFive (by omega) he

end Promo.UpperMulti
