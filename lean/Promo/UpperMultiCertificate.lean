import Promo.UpperMultiQuiet
import Promo.UpperMultiSearch
import Promo.SmallUpper

namespace Promo.UpperMulti

private def quickCheck (fuel : Nat) (bound : Int) (procs : List Body) : Bool :=
  SmallUpper.checkProgram fuel bound ⟨false, procs⟩

private theorem quickCheck_sound {fuel : Nat} {bound out : Int} {procs : List Body}
    (h : quickCheck fuel bound procs = true) (hh : ZeroHaltsWith procs out) : out ≤ bound := by
  obtain ⟨c, ⟨n, hn⟩, hp, ho⟩ := hh
  exact @SmallUpper.checkProgram_sound fuel bound out ⟨false, procs⟩ n c h rfl hn hp ho

def checkTable (fuel : Nat) (bound : Int) : List Body → Bool
  | [] => true
  | main :: rest =>
    if rest.all (quietBody 0 0) then
      quickCheck fuel bound [main]
    else
      quickCheck fuel bound (main :: rest)

theorem checkTable_sound {fuel : Nat} {bound out : Int} {procs : List Body} (hbound : 0 ≤ bound)
    (h : checkTable fuel bound procs = true) (hh : ZeroHaltsWith procs out) : out ≤ bound := by
  cases procs with
  | nil =>
    obtain ⟨c, ⟨n, hn⟩, _, ho⟩ := hh
    cases hn with
    | refl => exact ho ▸ hbound
    | tail hs _ => simp [getProc?, step] at hs
  | cons main rest =>
    by_cases hquiet : rest.all (quietBody 0 0) = true
    · have hq : quietTail (main :: rest) := quietTail_cons (List.all_eq_true.mp hquiet)
      simp [checkTable, hquiet] at h
      exact quickCheck_sound h (ZeroHaltsWith.quietTail hh hq)
    · simp [checkTable, hquiet] at h
      exact quickCheck_sound h hh

theorem le_of_eachCalledTable {procs : List Body} {out : Int} {slots budget bound : Nat} {check : List Body → Bool}
    (hslots : procs.length = slots + 1)
    (hcost : bodyTableCost procs = budget)
    (hvalid : ∀ b ∈ procs, validBody (slots + 1) b)
    (hb : budget ≤ bound)
    (hcert : eachCalledTable slots budget check = true)
    (hsound : ∀ p z, check p = true → ZeroHaltsWith p z → z ≤ (bound : Int))
    (hh : ZeroHaltsWith procs out) : out ≤ (bound : Int) := by
  rcases eachCalledTable_covers hcert hslots hcost hvalid with hno | hcheck
  · cases procs with
    | nil => simp at hslots
    | cons b rest =>
      have hfr : ∀ i ∈ b, i.sourceForm := fun i hi => (hvalid b List.mem_cons_self).2 i hi |>.1
      rw [← hslots] at hno
      have hle := zeroHaltsWith_le_of_noCalls (body := b) rfl hfr hno hh
      have hcost' : bodySourceCost b ≤ budget := by simp [bodyTableCost] at hcost; omega
      exact Int.le_trans hle (by
        have hbl := length_le_bodySourceCost hfr
        omega)
  · exact hsound procs out hcheck hh


/-- Lift checked bounds for procedure tables to retained sources containing a separator. -/
theorem haltsWith_le_of_certificate
    {src : String} {out : Int} {bound : Nat} {check : Nat → List Body → Bool}
    (hsize : progLen src ≤ bound) (hprocs : 2 ≤ (decode src).procs.length)
    (hcert : ∀ (slots budget : Nat), 1 ≤ slots → budget + 2 * slots ≤ bound →
      eachCalledTable slots budget (check (budget + 2 * slots)) = true)
    (hsound : ∀ n p z, check n p = true → ZeroHaltsWith p z → z ≤ (n : Int))
    (hh : HaltsWith src 0 out) : out ≤ (progLen src : Int) := by
  let p := (decode src).procs
  let slots := p.length - 1
  let cost := bodyTableCost (prune p)
  have hslots : (prune p).length = slots + 1 := by
    simp [slots]
    change 2 ≤ p.length at hprocs
    omega
  have hn : (p.map bodySourceCost).sum + 2 * slots = progLen src :=
    decodeSymbols_length_cost (filterSymbols src)
  have hle : cost ≤ (p.map bodySourceCost).sum := prune_sourceCost_le p
  have hslots' : 1 ≤ slots := by
    change 2 ≤ p.length at hprocs
    omega
  have hcost : cost + 2 * slots ≤ bound := by omega
  have hv : ∀ b ∈ prune p, validBody (slots + 1) b := by
    rw [← hslots, prune_length]
    exact prune_properties (decodeSymbols_sourceForm (filterSymbols src))
      (decodeSymbols_sourceAdjacent (filterSymbols src))
  have hout := le_of_eachCalledTable hslots rfl hv (by omega) (hcert slots cost hslots' hcost)
    (hsound (cost + 2 * slots)) (zeroHaltsWith_zeroInp hh).prune_static
  omega

end Promo.UpperMulti
