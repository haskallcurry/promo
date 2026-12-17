import Promo.UpperMultiDrift
import Promo.UpperMultiReflect

namespace Promo.UpperMulti

/-- Check bounded halting, repeatable execution, or a drifting recursive procedure. -/
def checkSmallMulti (bound : Nat) (p : List Body) : Bool :=
  checkTable 12 bound p || checkTable 32 bound p || checkTable 96 bound p || checkDrift 12 p

theorem checkSmallMulti_sound (bound : Nat) (p : List Body) (out : Int)
    (h : checkSmallMulti bound p = true) (hh : ZeroHaltsWith p out) : out ≤ (bound : Int) := by
  simp only [checkSmallMulti, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact checkTable_sound (by omega) h hh
  · exact checkTable_sound (by omega) h hh
  · exact checkTable_sound (by omega) h hh
  · exact (checkDrift_sound h hh).elim

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8000

certify_tree two0 : eachCalledTableTree 1 0 (checkSmallMulti 2) using 0
certify_tree two1 : eachCalledTableTree 1 1 (checkSmallMulti 3) using 0
certify_tree two2 : eachCalledTableTree 1 2 (checkSmallMulti 4) using 0
certify_tree two3 : eachCalledTableTree 1 3 (checkSmallMulti 5) using 0
certify_tree two4 : eachCalledTableTree 1 4 (checkSmallMulti 6) using 2
certify_tree two5 : eachCalledTableTree 1 5 (checkSmallMulti 7) using 4
certify_tree two6 : eachCalledTableTree 1 6 (checkSmallMulti 8) using 5

certify_tree three0 : eachCalledTableTree 2 0 (checkSmallMulti 4) using 0
certify_tree three1 : eachCalledTableTree 2 1 (checkSmallMulti 5) using 0
certify_tree three2 : eachCalledTableTree 2 2 (checkSmallMulti 6) using 0
certify_tree three3 : eachCalledTableTree 2 3 (checkSmallMulti 7) using 1
certify_tree three4 : eachCalledTableTree 2 4 (checkSmallMulti 8) using 3

certify_tree four0 : eachCalledTableTree 3 0 (checkSmallMulti 6) using 0
certify_tree four1 : eachCalledTableTree 3 1 (checkSmallMulti 7) using 0
certify_tree four2 : eachCalledTableTree 3 2 (checkSmallMulti 8) using 0

certify_tree five0 : eachCalledTableTree 4 0 (checkSmallMulti 8) using 0

theorem check_multi_cost_le_eight (slots cost : Nat) (hslots : 1 ≤ slots)
    (hcost : cost + 2 * slots ≤ 8) :
    eachCalledTable slots cost (checkSmallMulti (cost + 2 * slots)) = true := by
  have hs : slots = 1 ∨ slots = 2 ∨ slots = 3 ∨ slots = 4 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · have hc : cost = 0 ∨ cost = 1 ∨ cost = 2 ∨ cost = 3 ∨ cost = 4 ∨ cost = 5 ∨ cost = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact two0
    · exact two1
    · exact two2
    · exact two3
    · exact two4
    · exact two5
    · exact two6
  · have hc : cost = 0 ∨ cost = 1 ∨ cost = 2 ∨ cost = 3 ∨ cost = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact three0
    · exact three1
    · exact three2
    · exact three3
    · exact three4
  · have hc : cost = 0 ∨ cost = 1 ∨ cost = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · exact four0
    · exact four1
    · exact four2
  · have : cost = 0 := by omega
    subst cost
    exact five0

/-- At input zero, a halting source of retained length at most eight that defines two or
more procedures outputs at most its retained length. -/
theorem haltsWith_le_length_of_length_le_eight {src : String} {out : Int}
    (hsize : progLen src ≤ 8) (hprocs : 2 ≤ (decode src).procs.length)
    (hh : HaltsWith src 0 out) : out ≤ (progLen src : Int) :=
  haltsWith_le_of_certificate hsize hprocs check_multi_cost_le_eight checkSmallMulti_sound hh

theorem haltsWith_le_eight {src : String} {out : Int}
    (hsize : progLen src ≤ 8) (hprocs : 2 ≤ (decode src).procs.length)
    (hh : HaltsWith src 0 out) : out ≤ 8 := by
  have := haltsWith_le_length_of_length_le_eight hsize hprocs hh
  omega

end Promo.UpperMulti
