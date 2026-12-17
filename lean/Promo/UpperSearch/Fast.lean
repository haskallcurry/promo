import Promo.SmallUpperSign
import Promo.UpperGeometry
import Promo.UpperSingleCall
import Promo.UpperSearch.Words

namespace Promo.UpperSearch

/-- Prove the bound directly for one-call bodies, bodies with suitable tape
    geometry, and bodies that only decrease tape cells when checking one sign. -/
def geometryOrNonpositive : BodyCheck where
  accepts both bound body :=
    (UpperSingleCall.checkOneDynamic body &&
      decide ((UpperSingleCall.oneDynamicBound (bodySourceCost body) : Int) ≤ bound)) ||
        UpperGeometry.checkGeometry body || (!both && SmallUpper.noPositiveAdds body)
  sound := by
    intro both bound b z h hlen hh
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨hc, hbound⟩ | hg) | ⟨hmode, hn⟩
    · obtain ⟨hu, hl⟩ := UpperSingleCall.checkOneDynamic_sound hc hh
      exact ⟨Int.le_trans hu hbound, fun _ => Int.le_trans hl hbound⟩
    · obtain ⟨d, ⟨n, hr⟩, hp, ho⟩ := hh
      obtain ⟨hu, hl⟩ := UpperGeometry.checkGeometry_abs_sound hg hr hp
      rw [← ho]
      exact ⟨Int.le_trans hu hlen, fun _ => Int.le_trans hl hlen⟩
    · obtain ⟨d, ⟨n, hr⟩, _, ho⟩ := hh
      have hu := SmallUpper.single_noPositiveAdds_output_le_zero hn hr ho
      exact ⟨Int.le_trans hu (Int.le_trans (Int.natCast_nonneg _) hlen),
        fun he => by simp [he] at hmode⟩

end Promo.UpperSearch
