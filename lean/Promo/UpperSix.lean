import Promo.UpperSixSweep
import Promo.UpperSixShift

namespace Promo.UpperMulti

open SmallUpper

private def sweepBodies (dir : Int) : List (Int × Body) :=
  [(1, sweepBody dir 1 true false),
   (-1, sweepBody dir (-1) true false),
   (1, sweepBody dir 1 false false),
   (-1, sweepBody dir (-1) false false)]

private def remainingBodies : List (Int × Body) :=
  [(-1, sweepBody (-1) (-1) true true),
   (-1, rightTransferBody true),
   (-1, rightTransferBody false),
   (1, leftTransferBody),
   (-1, leftTransferBody)]

/-- Recognize the six-instruction recursive bodies covered by the sweep and
transfer invariants. -/
def checkSix : List Body → Bool
  | [[.add delta, .staticCall 1], body] =>
    (sweepBodies (-1) ++ sweepBodies 1 ++ remainingBodies).any fun (d, b) =>
      decide (delta = d) && decide (body = b)
  | _ => false

private theorem sweepBodies_sound {dir delta : Int} {body : Body} (hdir : dir ≠ 0)
    (h : (delta, body) ∈ sweepBodies dir) :
    NoHalt [sixMain delta, body] ⟨Tape.zero, 0, sixMain delta⟩ := by
  simp only [sweepBodies, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · cases h
    exact @sweep_noHalt dir 1 true false hdir (by decide) (by intro h; contradiction)
  · cases h
    exact @sweep_noHalt dir (-1) true false hdir (by decide) (by intro h; contradiction)
  · cases h
    exact @sweep_noHalt dir 1 false false hdir (by decide) (by intro h; contradiction)
  · cases h
    exact @sweep_noHalt dir (-1) false false hdir (by decide) (by intro h; contradiction)

private theorem remainingBodies_sound {delta : Int} {body : Body} (h : (delta, body) ∈ remainingBodies) :
    NoHalt [sixMain delta, body] ⟨Tape.zero, 0, sixMain delta⟩ := by
  simp only [remainingBodies, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · cases h
    exact @sweep_noHalt (-1) (-1) true true (by decide) (by decide) (by decide)
  · cases h
    exact @rightTransfer_noHalt true
  · cases h
    exact @rightTransfer_noHalt false
  · cases h
    exact @leftTransfer_noHalt 1 (by decide) (by decide)
  · cases h
    exact @leftTransfer_noHalt (-1) (by decide) (by decide)

theorem checkSix_sound {procs : List Body} {out : Int}
    (h : checkSix procs = true) (hh : ZeroHaltsWith procs out) : False := by
  fun_cases checkSix procs
  · rename_i delta body
    simp only [checkSix] at h
    have hm : (delta, body) ∈ sweepBodies (-1) ++ sweepBodies 1 ++ remainingBodies :=
      by
        obtain ⟨⟨d, b⟩, hm, he⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        simpa [he.1, he.2] using hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact noHalt_six_not_halts (@sweepBodies_sound (-1) _ _ (by decide) hm) hh
    · exact noHalt_six_not_halts (@sweepBodies_sound 1 _ _ (by decide) hm) hh
    · exact noHalt_six_not_halts (@remainingBodies_sound _ _ hm) hh
  · simp [checkSix, *] at h

end Promo.UpperMulti
