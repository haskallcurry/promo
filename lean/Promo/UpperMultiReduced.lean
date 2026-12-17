import Promo.UpperMultiCertificate
import Promo.UpperSearch.Reduction

namespace Promo.UpperMulti

/-- Tables with code in the tail have strictly less than the whole body budget in the entry. -/
theorem eachEntryCostTree_covers {count budget entryCost : Nat} {check : List Body → Bool}
    {main : Body} {rest : List Body}
    (hcheck : (eachEntryCostTree count budget entryCost check).passes = true)
    (hslots : rest.length = count)
    (hcost : bodyTableCost (main :: rest) = budget)
    (hentry : bodySourceCost main = entryCost)
    (hvalid : ∀ b ∈ main :: rest, validBody (count + 1) b) :
    noCalls (count + 1) Tape.zero 0 main = true ∨ check (main :: rest) = true := by
  have he := eachBody_covers_empty hcheck hentry (hvalid main List.mem_cons_self)
  by_cases hn : noCalls (count + 1) Tape.zero 0 main = true
  · exact Or.inl hn
  · right
    simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ite_false] at he
    have hc : bodyTableCost rest = budget - entryCost := by
      simp [bodyTableCost, hentry] at hcost ⊢
      omega
    have := eachTable_covers he hslots hc
      (fun b hb => hvalid b (List.mem_cons_of_mem _ hb))
    simpa using this

/-- Check only splits that leave a positive instruction budget for non-entry bodies. -/
def eachNonemptyTailTree (count budget : Nat) (check : List Body → Bool) : SearchTree :=
  .branch ((List.range budget).map fun entryCost => eachEntryCostTree count budget entryCost check)

theorem eachNonemptyTailTree_covers {count budget : Nat} {check : List Body → Bool}
    {main : Body} {rest : List Body}
    (hcheck : (eachNonemptyTailTree count budget check).passes = true)
    (hslots : rest.length = count)
    (hcost : bodyTableCost (main :: rest) = budget)
    (hentry : bodySourceCost main < budget)
    (hvalid : ∀ b ∈ main :: rest, validBody (count + 1) b) :
    noCalls (count + 1) Tape.zero 0 main = true ∨ check (main :: rest) = true := by
  simp only [eachNonemptyTailTree, SearchTree.passes_branch, List.all_map, Function.comp_apply,
    List.all_eq_true, List.mem_range] at hcheck
  exact eachEntryCostTree_covers (hcheck _ hentry) hslots hcost rfl hvalid

theorem eachNonemptyTailTree_of_entry_checks {count budget : Nat} {check : List Body → Bool}
    (h : ∀ i < budget, (eachEntryCostTree count budget i check).passes = true) :
    (eachNonemptyTailTree count budget check).passes = true := by
  simpa only [eachNonemptyTailTree, SearchTree.passes_branch, List.all_map, Function.comp_apply,
    List.all_eq_true, List.mem_range] using h

/-- A bound for a single body already expressed as decoded instructions. -/
def SingleBodyUpper (budget bound : Nat) : Prop :=
  ∀ (body : Body) (out : Int), bodySourceCost body ≤ budget →
    (∀ i ∈ body, i.sourceForm) → allAdjacent Instr.callAdjacent body →
    UpperSearch.HaltsBlank body out → out ≤ (bound : Int)

private theorem quiet_bound {count budget bound : Nat} {main : Body} {rest : List Body}
    {out : Int} (hvalid : validBody (count + 1) main) (hcost : bodySourceCost main ≤ budget)
    (hquiet : rest.all (quietBody 0 0) = true)
    (hsingle : SingleBodyUpper budget bound) (hh : ZeroHaltsWith (main :: rest) out) :
    out ≤ (bound : Int) := by
  apply hsingle main out hcost (fun i hi => (hvalid.2 i hi).1)
  · apply allAdjacent.imp _ hvalid.1
    intro i j h
    cases i <;> cases j <;> first | trivial | exact False.elim (of_decide_eq_false rfl h)
  · exact hh.quietTail (quietTail_cons (List.all_eq_true.mp hquiet))

private theorem all_empty_of_zero_cost {p : List Body}
    (hp : ∀ b ∈ p, ∀ i ∈ b, i.sourceForm) (hl : bodyTableCost p = 0) :
    ∀ b ∈ p, b = [] := by
  induction p with
  | nil => simp
  | cons b rest ih =>
    have hform := hp b List.mem_cons_self
    have hsz := length_le_bodySourceCost hform
    have hcost : bodySourceCost b + bodyTableCost rest = 0 := hl
    have hnil : b = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [List.mem_cons]
    intro a ha
    rcases ha with rfl | ha
    · exact hnil
    · exact ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) (by omega) a ha

/-- A checked search of positive-cost tails covers all tables, since a quiet tail reduces
to a single procedure and every table with zero tail cost is quiet. -/
theorem table_le_of_tail_certificate {count budget bound : Nat} {check : List Body → Bool}
    {main : Body} {rest : List Body} {out : Int}
    (hslots : rest.length = count)
    (hcost : bodyTableCost (main :: rest) = budget)
    (hvalid : ∀ b ∈ main :: rest, validBody (count + 1) b)
    (hbound : budget ≤ bound)
    (hsingle : SingleBodyUpper budget bound)
    (hcert : (eachNonemptyTailTree count budget check).passes = true)
    (hsound : ∀ p z, check p = true → (p.drop 1).all (quietBody 0 0) = false →
      ZeroHaltsWith p z → z ≤ (bound : Int))
    (hh : ZeroHaltsWith (main :: rest) out) : out ≤ (bound : Int) := by
  have hmain := hvalid main List.mem_cons_self
  have hsum : bodySourceCost main + bodyTableCost rest = budget := hcost
  by_cases hquiet : rest.all (quietBody 0 0) = true
  · exact quiet_bound hmain (by omega) hquiet hsingle hh
  have hentry : bodySourceCost main < budget := by
    by_cases hrest : bodyTableCost rest = 0
    · have hnil := all_empty_of_zero_cost (p := rest)
        (fun b hb i hi => (hvalid b (List.mem_cons_of_mem _ hb)).2 i hi |>.1) hrest
      exfalso
      apply hquiet
      exact List.all_eq_true.mpr (fun b hb => by rw [hnil b hb]; rfl)
    · omega
  rcases eachNonemptyTailTree_covers hcert hslots hcost hentry hvalid with hn | hc
  · have hn' : noCalls (main :: rest).length Tape.zero 0 main = true := by
      simpa [hslots, Nat.add_comm] using hn
    have hform : ∀ i ∈ main, i.sourceForm := fun i hi => (hmain.2 i hi).1
    have hu := zeroHaltsWith_le_of_noCalls (body := main) rfl hform hn' hh
    have hl := length_le_bodySourceCost hform
    omega
  · exact hsound (main :: rest) out hc (by change rest.all (quietBody 0 0) = false; simpa only [Bool.not_eq_true] using hquiet) hh

/-- Transfer a table bound through source decoding and erasure of absent static calls. -/
theorem haltsWith_le_of_table_bounds {src : String} {out : Int} {bound : Nat}
    (hsize : progLen src ≤ bound) (hprocs : 2 ≤ (decode src).procs.length)
    (hbounded : ∀ p z, 2 ≤ p.length → bodyTableCost p + 2 * (p.length - 1) ≤ bound →
      (∀ b ∈ p, validBody p.length b) → ZeroHaltsWith p z →
      z ≤ ((bodyTableCost p + 2 * (p.length - 1) : Nat) : Int))
    (hh : HaltsWith src 0 out) : out ≤ (progLen src : Int) := by
  let p := (decode src).procs
  let q := prune p
  have hlen : q.length = p.length := prune_length p
  have hq : 2 ≤ q.length := by simpa [hlen] using hprocs
  have hn : bodyTableCost p + 2 * (p.length - 1) = progLen src :=
    decodeSymbols_length_cost (filterSymbols src)
  have hc : bodyTableCost q ≤ bodyTableCost p := prune_sourceCost_le p
  have hvalid : ∀ b ∈ q, validBody q.length b := by
    rw [hlen]
    exact prune_properties (decodeSymbols_sourceForm (filterSymbols src))
      (decodeSymbols_sourceAdjacent (filterSymbols src))
  have hz := hbounded q out hq (by omega) hvalid (zeroHaltsWith_zeroInp hh).prune_static
  omega

end Promo.UpperMulti
