import Promo.Bounds
import Promo.SmallUpperBounds
import Promo.UpperMultiBounds
import Promo.UpperSearch.Seven
import Promo.UpperSearch.Eight
import Promo.UpperSearch.Nine
import Promo.UpperMultiNine

namespace Promo

/-- `iBB(n) = z` means a halting iPromo word of length exactly `n` outputs `z`,
    and every halting iPromo word of length exactly `n` outputs at most `z`. -/
def IBBEq (n : Nat) (z : Int) : Prop :=
  ExactWitness n z ∧ ∀ y, ExactWitness n y → y ≤ z

namespace Exact

private theorem upper_of_single_and_multi {n : Nat} {bound out : Int}
    (single : ∀ {src : String} {z : Int}, progLen src = n → HaltsWith src 0 z →
      (decode src).procs.length = 1 → z ≤ bound)
    (multi : ∀ {src : String} {z : Int}, progLen src = n → 2 ≤ (decode src).procs.length →
      HaltsWith src 0 z → z ≤ bound)
    (hw : ExactWitness n out) : out ≤ bound := by
  obtain ⟨src, _, hlen, hhalts⟩ := hw
  by_cases hcount : (decode src).procs.length = 1
  · exact single hlen hhalts hcount
  · have hne : (decode src).procs ≠ [] := decodeSymbols_procs_ne_nil (filterSymbols src)
    have hp := List.length_pos_iff.mpr hne
    exact multi hlen (by omega) hhalts

private theorem upper_small_of_single {n : Nat} {out : Int} (hn : n ≤ 8)
    (single : ∀ {src : String} {z : Int}, progLen src = n → HaltsWith src 0 z →
      (decode src).procs.length = 1 → z ≤ (n : Int))
    (hw : ExactWitness n out) : out ≤ (n : Int) := by
  apply upper_of_single_and_multi single ?_ hw
  intro src z hlen hcount hh
  have hout := UpperMulti.haltsWith_le_length_of_length_le_eight (src := src) (by omega) hcount hh
  simpa [hlen] using hout

/-- The Busy Beaver values for every iPromo length from zero through six are their lengths. -/
theorem iBB_eq_of_length_le_six {n : Nat} (hn : n ≤ 6) : IBBEq n (n : Int) := by
  refine ⟨?_, fun _ hw => upper_small_of_single (by omega) ?_ hw⟩
  · have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bounds.exact_0
    · exact Bounds.exact_1
    · exact Bounds.exact_2
    · exact Bounds.exact_3
    · exact Bounds.exact_4
    · exact Bounds.exact_5
    · exact Bounds.exact_6
  · intro src out hlen hh hcount
    have hb := SmallUpper.haltsWith_single_le_length_of_length_le_six (src := src) (by omega) hh hcount
    simpa [hlen] using hb

theorem iBB_0 : IBBEq 0 0 := iBB_eq_of_length_le_six (by decide)
theorem iBB_1 : IBBEq 1 1 := iBB_eq_of_length_le_six (by decide)
theorem iBB_2 : IBBEq 2 2 := iBB_eq_of_length_le_six (by decide)
theorem iBB_3 : IBBEq 3 3 := iBB_eq_of_length_le_six (by decide)
theorem iBB_4 : IBBEq 4 4 := iBB_eq_of_length_le_six (by decide)
theorem iBB_5 : IBBEq 5 5 := iBB_eq_of_length_le_six (by decide)
theorem iBB_6 : IBBEq 6 6 := iBB_eq_of_length_le_six (by decide)

theorem iBB_7 : IBBEq 7 7 :=
  ⟨Bounds.exact_7, fun _ hw => upper_small_of_single (by decide) UpperSearch.upper_single_at_seven hw⟩

/-- The Busy Beaver values for every iPromo length from zero through seven are their lengths. -/
theorem iBB_eq_of_length_le_seven {n : Nat} (hn : n ≤ 7) : IBBEq n (n : Int) := by
  by_cases h : n ≤ 6
  · exact iBB_eq_of_length_le_six h
  · have he : n = 7 := by omega
    subst n
    exact iBB_7

theorem iBB_8 : IBBEq 8 8 :=
  ⟨Bounds.exact_8, fun _ hw => upper_small_of_single (by decide) UpperSearch.upper_single_at_eight hw⟩

/-- The Busy Beaver values for every iPromo length from zero through eight are their lengths. -/
theorem iBB_eq_of_length_le_eight {n : Nat} (hn : n ≤ 8) : IBBEq n (n : Int) := by
  by_cases h : n ≤ 7
  · exact iBB_eq_of_length_le_seven h
  · have he : n = 8 := by omega
    subst n
    exact iBB_8

theorem iBB_9 : IBBEq 9 9 := by
  refine ⟨Bounds.exact_9, fun _ hw => upper_of_single_and_multi UpperSearch.upper_single_at_nine ?_ hw⟩
  intro src out hlen hcount hh
  have h := UpperMulti.haltsWith_le_length_of_length_le_nine (src := src) (by omega) hcount hh
  simpa [hlen] using h

/-- The Busy Beaver values for every iPromo length from zero through nine are their lengths. -/
theorem iBB_eq_of_length_le_nine {n : Nat} (hn : n ≤ 9) : IBBEq n (n : Int) := by
  by_cases h : n ≤ 8
  · exact iBB_eq_of_length_le_eight h
  · have he : n = 9 := by omega
    subst n
    exact iBB_9

end Exact
end Promo
