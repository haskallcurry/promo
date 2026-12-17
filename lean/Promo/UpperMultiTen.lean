import Promo.UpperMultiNine
import Promo.UpperMultiTenEntryTwo
import Promo.UpperMultiTenEntryThree
import Promo.UpperMultiTenEntryFour
import Promo.UpperMultiTenEntryFive
import Promo.UpperMultiTenEntrySix
import Promo.UpperMultiTenEntrySeven
import Promo.UpperMultiTenTall

namespace Promo.UpperMulti

set_option Elab.async false

certify_tree tenTwoEntry0 : cancelledEntryCostTree 1 8 0 checkTenCandidate using 0
certify_tree tenTwoEntry1 : cancelledEntryCostTree 1 8 1 checkTenCandidate using 0

private theorem cancelledEntryCheckTenTwo (entry : Nat) (he : entry < 8) :
    (cancelledEntryCostTree 1 8 entry checkTenCandidate).passes = true := by
  have hc : entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 ∨
      entry = 4 ∨ entry = 5 ∨ entry = 6 ∨ entry = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tenTwoEntry0
  · exact tenTwoEntry1
  · exact tenTwoEntry2
  · exact tenTwoEntry3
  · exact tenTwoEntry4
  · exact tenTwoEntry5
  · exact tenTwoEntry6
  · exact tenTwoEntry7

private def checkAtTen (effectiveLength : Nat) (p : List Body) : Bool :=
  if effectiveLength ≤ 9 then checkCandidate 9 p else checkTenCandidate p

private theorem certificate_at_ten (count : Nat) (hc : 1 ≤ count) (total : Nat)
    (ht : total + 2 * count ≤ 10) (entry : Nat) (he : entry < total) :
    (cancelledEntryCostTree count total entry (checkAtTen (total + 2 * count))).passes = true := by
  by_cases hn : total + 2 * count ≤ 9
  · have hcheck : checkAtTen (total + 2 * count) = checkCandidate 9 := by
      funext p
      simp [checkAtTen, hn]
    rw [hcheck]
    exact cancelledEntryCheckNine count total entry hc hn he
  · have hs : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 := by omega
    have hcheck : checkAtTen (total + 2 * count) = checkTenCandidate := by
      funext p
      simp [checkAtTen, hn]
    rw [hcheck]
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · have h : total = 8 := by omega
      subst total
      exact cancelledEntryCheckTenTwo entry he
    · have h : total = 6 := by omega
      subst total
      exact cancelledEntryCost_of_exact_tail_tree tenThree he
    · have h : total = 4 := by omega
      subst total
      exact cancelledEntryCost_of_exact_tail_tree tenFour he
    · have h : total = 2 := by omega
      subst total
      exact cancelledEntryCost_of_exact_tail_tree tenFive he
    · omega

private theorem checkAtTen_sound (n : Nat) (p : List Body) (z : Int) (_ : n ≤ 10)
    (hc : checkAtTen n p = true) (hquiet : (p.drop 1).all (quietBody 0 0) = false)
    (hh : ZeroHaltsWith p z) : z ≤ 10 := by
  by_cases hn : n ≤ 9
  · simp only [checkAtTen, hn, ite_true] at hc
    have h := checkCandidate_sound 9 p z hc hquiet hh
    omega
  · simp only [checkAtTen, hn, ite_false] at hc
    exact checkCandidate_sound 10 p z hc hquiet hh

/-- At input zero, a halting source of retained length at most ten that defines two or
more procedures outputs at most its retained length. -/
theorem haltsWith_le_length_of_length_le_ten {src : String} {out : Int}
    (hsize : progLen src ≤ 10) (hprocs : 2 ≤ (decode src).procs.length)
    (hh : HaltsWith src 0 out) : out ≤ (progLen src : Int) := by
  by_cases hn : progLen src ≤ 9
  · exact haltsWith_le_length_of_length_le_nine hn hprocs hh
  · have h := haltsWith_le_of_cancelled_certificates (bound := 10) (by decide)
      (by decide) hsize hprocs certificate_at_ten checkAtTen_sound hh
    omega

end Promo.UpperMulti
