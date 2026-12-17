import Promo.UpperSingleCallTrace
import Promo.UpperSearch.Reduction

namespace Promo.UpperSingleCall

/-!
With a single recursive call, all activation prefixes execute before any
suffix. If there are multiple activations, the prefixes must start at
distinct addresses. The first skipped call then gives a write site far
enough from the initial head to bound the number of activations.

Each prefix write can reach a given output cell at most once. The same holds
for suffix writes when their starts are distinct. If all suffix starts
coincide, the moves needed to make them coincide leave at most `n - 2 * k`
write instructions for `k` activations. Maximizing their contribution gives
the quadratic term in `oneDynamicBound`.
-/

/-- A bound for the absolute output of a halting single-call body of cost at most `n`. -/
def oneDynamicBound (n : Nat) : Nat := max n (1 + (n - 1) * (n - 1) / 8)

private theorem quadratic_bound {n k : Nat} (hn : 2 * k + 1 ≤ n) :
    1 + k * (n - 2 * k - 1) ≤ oneDynamicBound n := by
  let x : Int := (n : Int) - 1
  let r : Int := k
  have hid : 8 * (r * (x - 2 * r)) + (x - 4 * r) * (x - 4 * r) = x * x := by grind
  have hsq : 0 ≤ (x - 4 * r) * (x - 4 * r) := by
    by_cases hz : 0 ≤ x - 4 * r
    · exact Int.mul_nonneg hz hz
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hbig : 8 * (r * (x - 2 * r)) ≤ x * x := by omega
  have hx : ((n - 1 : Nat) : Int) = x := Int.natCast_sub (by omega)
  have hrem : ((n - 2 * k - 1 : Nat) : Int) = x - 2 * r := by
    rw [Int.natCast_sub (by omega), Int.natCast_sub (by omega)]
    simp only [Int.natCast_mul, Int.cast_ofNat_Int, x, r]
    omega
  rw [← hrem, ← hx] at hbig
  have hcast : ((k * (n - 2 * k - 1) * 8 : Nat) : Int) ≤
      (((n - 1) * (n - 1) : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.cast_ofNat_Int]
    rwa [Int.mul_comm _ 8]
  have hnat : k * (n - 2 * k - 1) * 8 ≤ (n - 1) * (n - 1) := Int.ofNat_le.mp hcast
  have hdiv := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr hnat
  exact Nat.le_trans (Nat.add_le_add_left hdiv 1) (Nat.le_max_right _ _)

private def attemptValue (a : Body) (u count : Nat) (off : Int) : Int :=
  repeatedWrites (profile a).writes 0 (descent a u) count ((count : Int) * descent a u - off)

private theorem blankEnters (a : Body) (u count : Nat) :
    Enters (prefixTape a u Tape.zero 0 count) (selector a u 0 count) u ↔
      attemptValue a u count u = 0 ∧ attemptValue a u count 0 ≠ 0 := by
  simp [Enters, prefixTape, selector, attemptValue, Tape.zero]

/-- Moving the call test forward by one stride keeps all prior contributions
and adds the contribution of the original prefix at the new test position. -/
private theorem attemptValue_succ (a : Body) (u n : Nat) (off : Int) :
    attemptValue a u (n + 1) off = attemptValue a u n off +
      writeValue (profile a).writes (((n + 1 : Nat) : Int) * descent a u - off) := by
  have hnext : ((n + 1 : Nat) : Int) * descent a u - off =
      (n : Int) * descent a u - off + descent a u := by
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega
  have hr := repeatedWrites_translate (profile a).writes 0 (descent a u) n
    ((n : Int) * descent a u - off) (descent a u)
  simp only [Int.zero_add] at hr
  simp only [attemptValue, repeatedWrites, Int.sub_zero, Int.zero_add, hnext, hr]
  omega

private theorem attemptValue_stationary {a : Body} {u : Nat} (hp : descent a u = 0) (n : Nat) (off : Int) :
    attemptValue a u n off = (n : Int) * writeValue (profile a).writes (-off) := by
  simp [attemptValue, hp, repeatedWrites_stationary]

private theorem Trace.nonzeroDescent {a b : Body} {u count : Nat} {e : Config}
    (tr : Trace a b u Tape.zero 0 count e) (hcount : 1 < count) : descent a u ≠ 0 := by
  intro hp
  have ⟨key0, guardNZ⟩ := (blankEnters a u 1).mp (tr.entered 1 (by decide) hcount)
  rw [attemptValue_stationary hp] at key0 guardNZ
  simp only [Int.natCast_one, Int.one_mul] at key0 guardNZ
  apply tr.stopped
  apply (blankEnters a u count).mpr
  simp only [attemptValue_stationary hp, key0, guardNZ, Int.mul_zero, Int.mul_eq_zero, or_false,
    ne_eq, Int.natCast_eq_zero, true_and]
  omega

private theorem Trace.lastWrite {a b : Body} {u count : Nat} {e : Config}
    (tr : Trace a b u Tape.zero 0 count e) (hcount : 1 < count) :
    ∃ w ∈ (profile a).writes,
      w.1 = (count : Int) * descent a u ∨ w.1 = (count : Int) * descent a u - u := by
  have hprev : 0 < count - 1 := by omega
  obtain ⟨hkey, hguard⟩ := (blankEnters a u (count - 1)).mp (tr.entered _ hprev (by omega))
  have hs := attemptValue_succ a u (count - 1) (u : Int)
  have hg := attemptValue_succ a u (count - 1) 0
  rw [Nat.sub_add_cancel (by omega : 1 ≤ count)] at hs hg
  rw [Int.sub_zero] at hg
  by_cases hkw : writeValue (profile a).writes ((count : Int) * descent a u - u) = 0
  · by_cases hgw : writeValue (profile a).writes ((count : Int) * descent a u) = 0
    · rw [hkw, hkey, Int.add_zero] at hs
      rw [hgw, Int.add_zero] at hg
      exact (tr.stopped ((blankEnters a u count).mpr ⟨hs, by rwa [hg]⟩)).elim
    · obtain ⟨w, hw, heq⟩ := writeValue_ne_zero_has_write hgw
      exact ⟨w, hw, Or.inl heq⟩
  · obtain ⟨w, hw, heq⟩ := writeValue_ne_zero_has_write hkw
    exact ⟨w, hw, Or.inr heq⟩

private theorem moveCost {a : Body} {u count : Nat} {w : Write} (ha : Linear a)
    (hcount : 0 < count) (hp : descent a u ≠ 0) (hw : w ∈ (profile a).writes)
    (hsite : w.1 = (count : Int) * descent a u ∨ w.1 = (count : Int) * descent a u - u) :
    2 * count - 1 ≤ (profile a).moves + u := by
  let p := descent a u
  let k : Int := 2 * (count : Int) - 1
  have hk : 0 ≤ k := by dsimp [k]; omega
  have hdef : p = (profile a).shift + u := rfl
  obtain ⟨hl, hr⟩ := (profileBounds ha).writeRoute w hw
  change p ≠ 0 at hp
  change w.1 = (count : Int) * p ∨ w.1 = (count : Int) * p - u at hsite
  have hgoal : k ≤ ((profile a).moves : Int) + u := by
    by_cases hdir : 0 < p
    · have hmul := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) hk
      rw [Int.mul_one] at hmul
      have hprod : k * p = 2 * ((count : Int) * p) - p := by
        simp [k, Int.sub_mul, Int.mul_assoc]
      rw [hprod] at hmul
      omega
    · have hmul := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -p by omega) hk
      rw [Int.mul_one] at hmul
      have hprod : k * (-p) = p - 2 * ((count : Int) * p) := by
        simp only [k, Int.mul_neg, Int.sub_mul, Int.one_mul, Int.mul_assoc]
        omega
      rw [hprod] at hmul
      omega
  dsimp only [k] at hgoal
  omega

private theorem allocation_bound {n count a b : Nat} (hc : 0 < count) (ha : 0 < a)
    (hn : 2 * count + a + b ≤ n) : a + count * b ≤ oneDynamicBound n := by
  have ha' : a - 1 ≤ count * (a - 1) := by
    have h := Nat.mul_le_mul_right (a - 1) (show 1 ≤ count by omega)
    simpa using h
  have hab : (a - 1) + b ≤ n - 2 * count - 1 := by omega
  have hb' := Nat.mul_le_mul_left count hab
  rw [Nat.mul_add] at hb'
  have hsum : a + count * b ≤ 1 + count * (n - 2 * count - 1) := by omega
  exact Nat.le_trans hsum (quadratic_bound (by omega))

private theorem Trace.bound {a b : Body} {u count n : Nat} {e : Config}
    (tr : Trace a b u Tape.zero 0 count e) (ha : Linear a) (hb : Linear b) (hu : 0 < u)
    (hn : a.length + u + b.length ≤ n) (q : Int) :
    e.tape q ≤ (oneDynamicBound n : Int) ∧ -e.tape q ≤ (oneDynamicBound n : Int) := by
  let pre := repeatedWrites (profile a).writes 0 (descent a u) count q
  let post := repeatedWrites (profile b).writes (selector a u 0 count) (returnSpacing b u) count q
  have he : e.tape q = pre + post := by simpa [prefixTape, Tape.zero, pre, post] using congrFun tr.tape q
  have combine {A B : Nat} (hpre : -(A : Int) ≤ pre ∧ pre ≤ A)
      (hpost : -(B : Int) ≤ post ∧ post ≤ B) (hcost : A + B ≤ oneDynamicBound n) :
      e.tape q ≤ (oneDynamicBound n : Int) ∧ -e.tape q ≤ (oneDynamicBound n : Int) := by omega
  have hp := tr.positive
  have pa := profileBounds ha
  have pb := profileBounds hb
  have ca := pa.cost
  have cb := pb.cost
  have hl : (profile a).writes.length + (profile b).writes.length ≤ oneDynamicBound n :=
    Nat.le_trans (by omega) (Nat.le_max_left _ _)
  by_cases hc : count = 1
  · have hpre := repeatedWrites_bound pa.unitWrites 0 (descent a u) count q
    have hpost := repeatedWrites_bound pb.unitWrites (selector a u 0 count) (returnSpacing b u) count q
    exact combine (by simpa [hc, pre] using hpre) (by simpa [hc, post] using hpost) hl
  · have hpne := tr.nonzeroDescent (by omega)
    have hpre := repeatedWrites_bound_distinct pa.unitWrites hpne 0 count q
    by_cases hs : returnSpacing b u = 0
    · obtain ⟨w, hw, hsite⟩ := tr.lastWrite (by omega)
      have hwalk := moveCost ha hp hpne hw hsite
      have hpos := List.length_pos_of_mem hw
      have hmove : u ≤ (profile b).moves := by
        have hshift := pb.displacement.2
        unfold returnSpacing at hs
        omega
      have hcap : 2 * count + (profile a).writes.length + (profile b).writes.length ≤ n := by omega
      have hpost := repeatedWrites_bound pb.unitWrites (selector a u 0 count) (returnSpacing b u) count q
      exact combine (A := (profile a).writes.length) (B := count * (profile b).writes.length)
        hpre (by simpa only [Int.natCast_mul] using hpost) (allocation_bound hp hpos hcap)
    · have hpost := repeatedWrites_bound_distinct pb.unitWrites hs (selector a u 0 count) count q
      exact combine hpre hpost hl

theorem haltsBlank_body_bound {a b : Body} {u n : Nat} {z : Int}
    (ha : Linear a) (hb : Linear b) (hu : 0 < u) (hn : a.length + u + b.length ≤ n)
    (hh : UpperSearch.HaltsBlank (body a u b) z) :
    z ≤ (oneDynamicBound n : Int) ∧ -z ≤ (oneDynamicBound n : Int) := by
  obtain ⟨e, ⟨steps, hr⟩, he, rfl⟩ := hh
  obtain ⟨count, ht⟩ := trace ha hb u hr he
  exact ht.bound ha hb hu hn e.head

private def splitBody : Body → Option (Body × Nat × Body)
  | [] => none
  | i :: rest =>
    if unitInstr i then
      (splitBody rest).map fun (a, u, b) => (i :: a, u, b)
    else
      match i with
      | .dynCall u => if 0 < u ∧ rest.all unitInstr = true then some ([], u, rest) else none
      | _ => none

private theorem splitBody_sound {word a b : Body} {u : Nat} (h : splitBody word = some (a, u, b)) :
    word = body a u b ∧ Linear a ∧ 0 < u ∧ Linear b := by
  induction word generalizing a u b with
  | nil => simp [splitBody] at h
  | cons i rest ih =>
    by_cases hi : unitInstr i = true
    · simp only [splitBody, hi, ite_true] at h
      cases hr : splitBody rest with
      | none => simp [hr] at h
      | some pieces =>
        obtain ⟨a', u', b'⟩ := pieces
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, ha, hu, hb⟩ := ih hr
        exact ⟨rfl, linear_cons.mpr ⟨hi, ha⟩, hu, hb⟩
    · cases i with
      | add _ | move _ => simp [splitBody, hi] at h
      | staticCall _ | schedMove _ => simp [splitBody, unitInstr] at h
      | dynCall v =>
        simp only [splitBody, unitInstr, Bool.false_eq_true, ite_false] at h
        split at h
        · rename_i hrest
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, hrest.1, hrest.2⟩
        · contradiction

private theorem splitBody_body {a b : Body} {u : Nat} (ha : Linear a) (hb : Linear b) (hu : 0 < u) :
    splitBody (body a u b) = some (a, u, b) := by
  induction a with
  | nil => simp [body, splitBody, unitInstr, hu, show b.all unitInstr = true from hb]
  | cons i rest ih =>
    obtain ⟨hi, hr⟩ := linear_cons.mp ha
    simp [body, splitBody, hi, show splitBody (rest ++ .dynCall u :: b) = some (rest, u, b) from ih hr]

/-- Accept exactly the unit move and add bodies with one positive-offset dynamic call. -/
def checkOneDynamic (b : Body) : Bool := (splitBody b).isSome

theorem checkOneDynamic_body {a b : Body} {u : Nat} (ha : Linear a) (hb : Linear b) (hu : 0 < u) :
    checkOneDynamic (body a u b) = true := by
  simp [checkOneDynamic, splitBody_body ha hb hu]

private theorem body_cost {a b : Body} {u : Nat} (ha : Linear a) (hb : Linear b) :
    bodySourceCost (body a u b) = a.length + u + b.length := by
  have h₁ := linearCost ha
  have h₂ := linearCost hb
  simp only [body, bodySourceCost, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, Instr.sourceCost] at h₁ h₂ ⊢
  omega

theorem checkOneDynamic_sound_of_le {b : Body} {n : Nat} {z : Int}
    (h : checkOneDynamic b = true) (hn : bodySourceCost b ≤ n) (hh : UpperSearch.HaltsBlank b z) :
    z ≤ (oneDynamicBound n : Int) ∧ -z ≤ (oneDynamicBound n : Int) := by
  cases hsplit : splitBody b with
  | none => simp [checkOneDynamic, hsplit] at h
  | some pieces =>
    obtain ⟨a, u, rest⟩ := pieces
    obtain ⟨rfl, ha, hu, hb⟩ := splitBody_sound hsplit
    rw [body_cost ha hb] at hn
    exact haltsBlank_body_bound ha hb hu hn hh

theorem checkOneDynamic_sound {b : Body} {z : Int}
    (h : checkOneDynamic b = true) (hh : UpperSearch.HaltsBlank b z) :
    z ≤ (oneDynamicBound (bodySourceCost b) : Int) ∧ -z ≤ (oneDynamicBound (bodySourceCost b) : Int) :=
  checkOneDynamic_sound_of_le h (Nat.le_refl _) hh

end Promo.UpperSingleCall
