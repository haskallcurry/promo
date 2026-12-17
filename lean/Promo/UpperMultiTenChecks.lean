import Promo.UpperMultiPotential
import Promo.UpperMultiTrail
import Promo.UpperMultiplier
import Promo.UpperMultiplierWalk
import Promo.UpperSix

namespace Promo.UpperMulti

/-- Check a nonquiet table. The coverage proof handles quiet tables by using the
one-procedure bound. -/
def checkCandidate (bound : Nat) (p : List Body) : Bool :=
  (p.drop 1).all (quietBody 0 0) ||
  checkNonpositive p || checkFlat bound p ||
  checkDrift 12 p || checkTrail p || checkSix p || checkMultiplier p || checkMultiplierWalk p ||
  checkTable 12 bound p || checkTable 32 bound p || checkTable 96 bound p

theorem checkCandidate_sound (bound : Nat) (p : List Body) (out : Int)
    (h : checkCandidate bound p = true) (hquiet : (p.drop 1).all (quietBody 0 0) = false)
    (hh : ZeroHaltsWith p out) : out ≤ (bound : Int) := by
  simp only [checkCandidate, hquiet, Bool.false_or, Bool.or_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · have := checkNonpositive_sound h hh
    omega
  · exact checkFlat_sound h hh
  · exact (checkDrift_sound h hh).elim
  · exact (checkTrail_sound h hh).elim
  · exact (checkSix_sound h hh).elim
  · exact (checkMultiplier_sound h hh).elim
  · exact (checkMultiplierWalk_sound h hh).elim
  · exact checkTable_sound (by omega) h hh
  · exact checkTable_sound (by omega) h hh
  · exact checkTable_sound (by omega) h hh

abbrev checkTenCandidate := checkCandidate 10

end Promo.UpperMulti
