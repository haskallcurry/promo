import Promo.UpperMultiBounds
import Promo.UpperMultiCancelCertificate
import Promo.UpperMultiNineChecks

namespace Promo.UpperMulti

/-- At input zero, a halting source of retained length at most nine that defines two or
more procedures outputs at most its retained length. -/
theorem haltsWith_le_length_of_length_le_nine {src : String} {out : Int}
    (hsize : progLen src ≤ 9) (hprocs : 2 ≤ (decode src).procs.length)
    (hh : HaltsWith src 0 out) : out ≤ (progLen src : Int) := by
  by_cases hs : progLen src ≤ 8
  · exact haltsWith_le_length_of_length_le_eight hs hprocs hh
  · have hout := haltsWith_le_of_cancelled_certificates (bound := 9)
      (check := fun _ => checkCandidate 9) (by decide) (by decide)
      hsize hprocs (fun count hc total ht entry he => cancelledEntryCheckNine count total entry hc ht he)
      (fun _ p z _ => checkCandidate_sound 9 p z) hh
    omega

end Promo.UpperMulti
