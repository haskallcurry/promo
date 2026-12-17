import Promo.UpperMultiCancelSearch
import Promo.UpperMultiCancelEight

namespace Promo.UpperMulti

private theorem quiet_of_zero_cancel_cost {p : List Body} (hcost : cancelTableCost p = 0)
    (hform : ∀ b ∈ p, ∀ i ∈ b, i.sourceForm) :
    p.all (quietBody 0 0) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hc : cancelBodyCostFrom none b ∈ p.map (cancelBodyCostFrom none) :=
    List.mem_map.mpr ⟨b, hb, rfl⟩
  have le_sum_of_mem {xs : List Nat} {n : Nat} (hn : n ∈ xs) : n ≤ xs.sum := by
    induction xs with
    | nil => simp at hn
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · have := ih hn
        omega
  have hg := le_sum_of_mem hc
  change cancelBodyCostFrom none b ≤ cancelTableCost p at hg
  have hl := length_le_bodySourceCost (hform b hb)
  have hs := bodySourceCost_le_cancelBodyCostFrom none b
  have hnil := List.length_eq_zero_iff.mp (show b.length = 0 by omega)
  rw [hnil]
  rfl

/-- A bounded certificate for tables with a positive-weight tail. Quiet tails, including
all empty tails, are covered by the one-procedure bound. -/
theorem cancelled_table_le_of_certificate
    {p : List Body} {bound : Nat} {out : Int} {check : Nat → List Body → Bool}
    (hbound : 8 ≤ bound) (hupper : bound ≤ 10) (hprocs : 2 ≤ p.length)
    (hcost : cancelTableCost p + 2 * (p.length - 1) ≤ bound)
    (hvalid : ∀ b ∈ p, cancelValidBody p.length b)
    (hcert : ∀ count, 1 ≤ count → ∀ total, total + 2 * count ≤ bound → ∀ entry, entry < total →
      (cancelledEntryCostTree count total entry (check (total + 2 * count))).passes = true)
    (hsound : ∀ n p z, n ≤ bound → check n p = true → (p.drop 1).all (quietBody 0 0) = false →
      ZeroHaltsWith p z → z ≤ (bound : Int))
    (hh : ZeroHaltsWith p out) : out ≤ (bound : Int) := by
  cases p with
  | nil => simp at hprocs
  | cons main rest =>
    let count := rest.length
    have hc : 1 ≤ count := by change 2 ≤ count + 1 at hprocs; omega
    have hsum : cancelBodyCostFrom none main + cancelTableCost rest + 2 * count ≤ bound := hcost
    have hbudget : cancelTableCost (main :: rest) + 2 * count ≤ bound := hsum
    have hm := hvalid main List.mem_cons_self
    have hform : ∀ i ∈ main, i.sourceForm := fun i hi => (hm.2 i hi).1
    have hmain : cancelBodyCostFrom none main ≤ bound - 2 * count := by omega
    by_cases hquiet : rest.all (quietBody 0 0) = true
    · have hsmall : cancelBodyCostFrom none main ≤ 8 := by omega
      have hz := upper_cancelled_single_at_eight hsmall hform
        (hh.quietTail (quietTail_cons (List.all_eq_true.mp hquiet)))
      omega
    have hentry : cancelBodyCostFrom none main < cancelTableCost (main :: rest) := by
      by_cases hrest : cancelTableCost rest = 0
      · exfalso
        apply hquiet
        exact quiet_of_zero_cancel_cost hrest
          (fun b hb i hi => (hvalid b (List.mem_cons_of_mem _ hb)).2 i hi |>.1)

      · change cancelBodyCostFrom none main < cancelBodyCostFrom none main + cancelTableCost rest
        omega
    have hentryCheck := hcert count hc _ hbudget _ hentry
    rcases cancelledEntryCostTree_covers hentryCheck rfl rfl rfl hvalid with hn | hp
    · have hu := zeroHaltsWith_le_of_noCalls (procs := main :: rest) (body := main) rfl hform hn hh
      have hlen := length_le_bodySourceCost hform
      have hnorm := bodySourceCost_le_cancelBodyCostFrom none main
      omega
    · apply hsound _ (main :: rest) out hbudget hp _ hh
      change rest.all (quietBody 0 0) = false
      simpa only [Bool.not_eq_true] using hquiet

/-- Apply normalization and the bounded certificate to a source with a procedure separator. -/
theorem haltsWith_le_of_cancelled_certificates {src : String} {out : Int} {bound : Nat}
    {check : Nat → List Body → Bool}
    (hb : 8 ≤ bound) (hupper : bound ≤ 10)
    (hsize : progLen src ≤ bound) (hprocs : 2 ≤ (decode src).procs.length)
    (hcert : ∀ count, 1 ≤ count → ∀ total, total + 2 * count ≤ bound → ∀ entry, entry < total →
      (cancelledEntryCostTree count total entry (check (total + 2 * count))).passes = true)
    (hsound : ∀ n p z, n ≤ bound → check n p = true → (p.drop 1).all (quietBody 0 0) = false →
      ZeroHaltsWith p z → z ≤ (bound : Int))
    (hh : HaltsWith src 0 out) : out ≤ (bound : Int) := by
  let p := (decode src).procs
  have hvalid : ∀ b ∈ prune p, validBody (prune p).length b := by
    rw [prune_length]
    exact prune_properties (decodeSymbols_sourceForm (filterSymbols src))
      (decodeSymbols_sourceAdjacent (filterSymbols src))
  obtain ⟨q, hq, hcost', hv, hr⟩ :=
    exists_cancelled_table hvalid (zeroHaltsWith_zeroInp hh).prune_static
  rw [prune_length] at hq
  have hlen : bodyTableCost p + 2 * (p.length - 1) = progLen src :=
    decodeSymbols_length_cost (filterSymbols src)
  have hc : bodyTableCost (prune p) ≤ bodyTableCost p := prune_sourceCost_le p
  apply cancelled_table_le_of_certificate hb hupper (p := q) _ _ hv hcert hsound hr
  · rw [hq]
    exact hprocs
  · rw [hq]
    omega

end Promo.UpperMulti
