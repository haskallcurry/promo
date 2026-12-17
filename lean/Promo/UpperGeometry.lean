import Promo.UpperMultiQuiet

namespace Promo.UpperGeometry

/-- Orient coordinates to the right by default, or to the left when `left` is true. -/
def orient (left : Bool) (x : Int) : Int := if left then -x else x

private theorem orient_add (left : Bool) (a b : Int) :
    orient left (a + b) = orient left a + orient left b := by
  cases left <;> simp [orient] <;> omega

private theorem orient_sub (left : Bool) (a b : Int) :
    orient left (a - b) = orient left a - orient left b := by
  cases left <;> simp [orient] <;> omega

structure Profile where
  shift : Int
  writeMargin : Option Int
  callMargin : Option Int
  unitAdds : Bool

private def insertMargin (x : Int) (old : Option Int) : Option Int :=
  some (min x (old.getD x))

/-- Nominal displacement and minimum distances from the nominal end to writes
    and call targets, all in the chosen orientation. A dynamic call's shift is
    zero when its callee returns at its target. -/
def scan (left : Bool) : Body → Profile
  | [] => ⟨0, none, none, true⟩
  | i :: rest =>
    let p := scan left rest
    match i with
    | .add d =>
      { p with writeMargin := insertMargin (-p.shift) p.writeMargin
               unitAdds := decide (-1 ≤ d ∧ d ≤ 1) && p.unitAdds }
    | .move d => { p with shift := orient left d + p.shift }
    | .schedMove k => { p with shift := p.shift - orient left k }
    | .staticCall _ => { p with callMargin := insertMargin (-p.shift) p.callMargin }
    | .dynCall k =>
      { p with callMargin := insertMargin (orient left k - p.shift) p.callMargin }

/-- A missing margin imposes no bound because the fragment has no such sites. -/
def MarginAtLeast (lower : Int) : Option Int → Prop
  | none => True
  | some margin => lower ≤ margin

private theorem margin_insert (bound x : Int) (old : Option Int) :
    MarginAtLeast bound (insertMargin x old) ↔ bound ≤ x ∧ MarginAtLeast bound old := by
  cases old <;> simp [MarginAtLeast, insertMargin, Int.le_min]

private theorem margin_getD (old : Option Int) (fallback : Int) :
    MarginAtLeast (old.getD fallback) old := by
  cases old <;> simp [MarginAtLeast]

/-- Each site's margin meets its threshold, and an individual write increases
    or decreases any cell by at most one. -/
def Profile.allowed (p : Profile) (writes calls : Int) : Prop :=
  MarginAtLeast writes p.writeMargin ∧ MarginAtLeast calls p.callMargin ∧ p.unitAdds = true

private abbrev lookup (procs : List Body) (k : Nat) : Body := (getProc? procs k).getD []

private theorem guarded_lookup_mem (procs : List Body) (k : Nat) (guard : Prop) [Decidable guard] :
    let b := if guard then lookup procs k else []
    b = [] ∨ b ∈ procs := by
  dsimp only
  by_cases hg : guard
  · rw [ite_eq_left hg]
    cases h : getProc? procs k with
    | none => exact Or.inl (by simp [lookup, h])
    | some b => exact Or.inr (by simpa [lookup, h] using List.mem_of_getElem? h)
  · simp [hg]

private theorem static_step (procs : List Body) (rest : Body) (t : Tape) (h : Int) (k : Nat) :
    step procs ⟨t, h, .staticCall k :: rest⟩ =
      some ⟨t, h, (if t h ≠ 0 then lookup procs k else []) ++ rest⟩ := by
  by_cases hz : t h = 0
  · simp [step, hz]
  · cases hg : getProc? procs k <;> simp [step, hz, hg, lookup]

private theorem dynamic_step (procs : List Body) (rest : Body) (t : Tape) (h : Int) (k : Nat) :
    step procs ⟨t, h, .dynCall k :: rest⟩ =
      some ⟨t, h + k, (if t (h + k) ≠ 0 ∧ 0 ≤ t h then lookup procs (t h).toNat else []) ++
        .schedMove k :: rest⟩ := by
  by_cases hg : t (h + k) = 0
  · simp [step, hg]
  · by_cases hp : 0 ≤ t h
    · cases hget : getProc? procs (t h).toNat <;> simp [step, hg, hp, hget, lookup]
    · simp [step, hg, hp]

structure ReturnEffect (left : Bool) (writes calls : Int) (t : Tape) (h : Int) (b : Body)
    (c : Config) : Prop where
  head_le : orient left c.head ≤ orient left h + (scan left b).shift
  untouched : ∀ a, orient left a < orient left c.head + writes → c.tape a = t a
  bounded : ∀ neg a, orient left a < orient left c.head + writes + calls →
    orient neg (c.tape a) ≤ orient neg (t a) + (b.length : Int)

/-- Completed calls shift the continuation only backwards in the chosen
    orientation. Since its final head is at least `calls` behind each callee's
    return head, every cell in the region bounded by `writes + calls` is
    unchanged by callees and can increase only by direct writes. -/
theorem return_effect {procs : List Body} {left : Bool} {writes calls : Int}
    (nonneg : 0 ≤ calls)
    (procsOK : ∀ body ∈ procs, (scan left body).shift ≤ 0 ∧ (scan left body).allowed writes calls)
    {n : Nat} {t : Tape} {h : Int} {b : Body} {c : Config}
    (run : StepN procs n ⟨t, h, b⟩ c) (halt : c.pending = [])
    (safe : (scan left b).allowed writes calls) : ReturnEffect left writes calls t h b c := by
  induction n using Nat.strongRecOn generalizing t h b c with
  | ind n ih =>
    have after_call {k : Nat} {target : Int} {callee rest : Body}
        (hk : k < n) (available : callee = [] ∨ callee ∈ procs)
        (hr : StepN procs k ⟨t, target, callee ++ rest⟩ c)
        (hrest : (scan left rest).allowed writes calls)
        (gap : (scan left rest).shift ≤ -calls) : ReturnEffect left writes calls t target rest c := by
      obtain ⟨m, l, u, j, hlen, subrun, tailrun⟩ := UpperMulti.split_halt hr halt
      have ⟨hj, hu⟩ : orient left j ≤ orient left target ∧
          ∀ a, orient left a < orient left j + writes → u a = t a := by
        rcases available with empty | present
        · subst callee
          cases subrun with
          | refl => exact ⟨Int.le_refl _, fun _ _ => rfl⟩
          | tail hs _ => simp [step] at hs
        · obtain ⟨hshift, hbody⟩ := procsOK callee present
          have effect := ih m (by omega) subrun rfl hbody
          have hj := effect.head_le
          change orient left j ≤ orient left target + (scan left callee).shift at hj
          exact ⟨by omega, effect.untouched⟩
      have effect := ih l (by omega) tailrun halt hrest
      have hend := effect.head_le
      refine ⟨by omega, ?_, ?_⟩
      · intro a ha
        exact (effect.untouched a ha).trans (hu a (by omega))
      · intro neg a ha
        simpa only [hu a (by omega)] using effect.bounded neg a ha
    cases n with
    | zero =>
      cases run
      change b = [] at halt
      subst b
      exact ⟨by simp [scan], fun _ _ => rfl, by simp⟩
    | succ n =>
      cases b with
      | nil =>
        cases run with
        | tail hs _ => simp [step] at hs
      | cons i rest =>
        cases run with
        | tail hs hr =>
          cases i with
          | add d =>
            have hdata : (writes ≤ -(scan left rest).shift ∧ MarginAtLeast writes (scan left rest).writeMargin) ∧
                MarginAtLeast calls (scan left rest).callMargin ∧
                (-1 ≤ d ∧ d ≤ 1) ∧ (scan left rest).unitAdds = true := by
              simpa [scan, Profile.allowed, margin_insert] using safe
            obtain ⟨⟨hwrite, hw⟩, hcall, hd, hunit⟩ := hdata
            simp only [step, Option.some.injEq] at hs
            cases hs
            have effect := ih n (by omega) hr halt ⟨hw, hcall, hunit⟩
            have hend := effect.head_le
            refine ⟨hend, ?_, ?_⟩
            · intro a ha
              exact (effect.untouched a ha).trans (Tape.add_other _ (by intro eq; subst a; omega) d)
            · intro neg a ha
              have hupper := effect.bounded neg a ha
              by_cases eq : a = h
              · subst a
                rw [Tape.add_self, orient_add] at hupper
                have hdelta : orient neg d ≤ 1 := by cases neg <;> simp [orient] <;> omega
                simp only [List.length_cons, Int.natCast_succ]
                omega
              · rw [Tape.add_other _ eq] at hupper
                simp only [List.length_cons, Int.natCast_succ]
                omega
          | move d =>
            simp only [step, Option.some.injEq] at hs
            cases hs
            have effect := ih n (by omega) hr halt safe
            refine ⟨?_, effect.untouched, fun neg a ha => ?_⟩
            · simpa only [scan, orient_add, Int.add_assoc] using effect.head_le
            · exact Int.le_trans (effect.bounded neg a ha) (by simp <;> omega)
          | schedMove k =>
            simp only [step, Option.some.injEq] at hs
            cases hs
            have effect := ih n (by omega) hr halt safe
            refine ⟨?_, effect.untouched, fun neg a ha => ?_⟩
            · have bound := effect.head_le
              simp only [scan, orient_sub] at bound ⊢
              omega
            · exact Int.le_trans (effect.bounded neg a ha) (by simp <;> omega)
          | staticCall k =>
            have hdata : MarginAtLeast writes (scan left rest).writeMargin ∧
                (calls ≤ -(scan left rest).shift ∧ MarginAtLeast calls (scan left rest).callMargin) ∧
                (scan left rest).unitAdds = true := by
              simpa [scan, Profile.allowed, margin_insert] using safe
            obtain ⟨hw, ⟨hgap, hc⟩, hu⟩ := hdata
            rw [static_step] at hs
            cases hs
            have effect := after_call (by omega) (guarded_lookup_mem procs k (t h ≠ 0))
              hr ⟨hw, hc, hu⟩ (by omega)
            exact ⟨effect.head_le, effect.untouched,
              fun neg a ha => Int.le_trans (effect.bounded neg a ha) (by simp <;> omega)⟩
          | dynCall k =>
            have hdata : MarginAtLeast writes (scan left rest).writeMargin ∧
                (calls ≤ orient left k - (scan left rest).shift ∧ MarginAtLeast calls (scan left rest).callMargin) ∧
                (scan left rest).unitAdds = true := by
              simpa [scan, Profile.allowed, margin_insert] using safe
            obtain ⟨hw, ⟨hgap, hc⟩, hu⟩ := hdata
            rw [dynamic_step] at hs
            cases hs
            have hrest : (scan left (.schedMove k :: rest)).allowed writes calls := ⟨hw, hc, hu⟩
            have gap : (scan left (.schedMove k :: rest)).shift ≤ -calls := by
              simp only [scan]
              omega
            have effect := after_call (by omega)
              (guarded_lookup_mem procs (t h).toNat (t (h + k) ≠ 0 ∧ 0 ≤ t h)) hr hrest gap
            refine ⟨?_, effect.untouched, effect.bounded⟩
            have hle := effect.head_le
            simp only [scan, orient_add] at hle ⊢
            omega

private def accepts (p : Profile) : Bool :=
  let w := p.writeMargin.getD 1
  let c := p.callMargin.getD (max 0 (1 - w))
  decide (p.shift ≤ 0) && decide (0 ≤ c) && decide (0 < w + c) && p.unitAdds

private theorem accepted_margins {p : Profile} (accept : accepts p = true) :
    ∃ w c, p.shift ≤ 0 ∧ 0 ≤ c ∧ 0 < w + c ∧ p.allowed w c := by
  let w := p.writeMargin.getD 1
  let c := p.callMargin.getD (max 0 (1 - w))
  have ⟨⟨⟨hshift, hnonneg⟩, hpos⟩, hadd⟩ :
      ((p.shift ≤ 0 ∧ 0 ≤ c) ∧ 0 < w + c) ∧ p.unitAdds = true := by
    simpa [accepts, w, c] using accept
  exact ⟨w, c, hshift, hnonneg, hpos, margin_getD _ _, margin_getD _ _, hadd⟩

/-- Check both orientations for a singleton program whose callees cannot add
    to the output cell. Each orientation needs one backwards scan. -/
def checkGeometry (b : Body) : Bool := accepts (scan false b) || accepts (scan true b)

private theorem blank_output_bound {left : Bool} {writes calls : Int} {h : Int} {b : Body} {c : Config}
    (effect : ReturnEffect left writes calls Tape.zero h b c) (pos : 0 < writes + calls) :
    c.tape c.head ≤ (b.length : Int) ∧ -c.tape c.head ≤ (b.length : Int) := by
  have bound (neg : Bool) := effect.bounded neg c.head (by omega)
  simpa [Tape.zero, orient] using And.intro (bound false) (bound true)

private theorem accepts_sound {left : Bool} {b : Body} (accept : accepts (scan left b) = true)
    {n : Nat} {c : Config} (run : StepN [b] n ⟨Tape.zero, 0, b⟩ c) (halt : c.pending = []) :
    c.tape c.head ≤ (b.length : Int) ∧ -c.tape c.head ≤ (b.length : Int) := by
  obtain ⟨w, g, hshift, hnonneg, hpos, hs⟩ := accepted_margins accept
  have hprocs : ∀ body ∈ [b], (scan left body).shift ≤ 0 ∧ (scan left body).allowed w g := by
    intro body hmem
    have hb : body = b := by simpa using hmem
    subst body
    exact ⟨hshift, hs⟩
  have effect := return_effect hnonneg hprocs run halt hs
  exact blank_output_bound effect hpos

theorem checkGeometry_abs_sound {b : Body} (h : checkGeometry b = true) {n : Nat} {c : Config}
    (run : StepN [b] n ⟨Tape.zero, 0, b⟩ c) (halt : c.pending = []) :
    c.tape c.head ≤ (b.length : Int) ∧ -c.tape c.head ≤ (b.length : Int) := by
  rcases Bool.or_eq_true_iff.mp h with h | h <;> exact accepts_sound h run halt

theorem checkGeometry_sound {b : Body} (h : checkGeometry b = true) {n : Nat} {c : Config}
    (run : StepN [b] n ⟨Tape.zero, 0, b⟩ c) (halt : c.pending = []) :
    c.tape c.head ≤ (b.length : Int) := (checkGeometry_abs_sound h run halt).1

private def mergeMargin (a b : Option Int) : Option Int :=
  match a with
  | none => b
  | some x => insertMargin x b

private theorem margin_merge (bound : Int) (a b : Option Int) :
    MarginAtLeast bound (mergeMargin a b) ↔ MarginAtLeast bound a ∧ MarginAtLeast bound b := by
  cases a with
  | none => simp [mergeMargin, MarginAtLeast]
  | some x => exact margin_insert bound x b

private def merge (a b : Profile) : Profile :=
  ⟨max a.shift b.shift, mergeMargin a.writeMargin b.writeMargin,
    mergeMargin a.callMargin b.callMargin, a.unitAdds && b.unitAdds⟩

private def tableScan (left : Bool) : List Body → Profile
  | [] => ⟨0, none, none, true⟩
  | b :: rest => merge (scan left b) (tableScan left rest)

private theorem tableScan_sound {left : Bool} {procs : List Body} {writes calls : Int}
    (shift : (tableScan left procs).shift ≤ 0) (safe : (tableScan left procs).allowed writes calls)
    (b : Body) (hmem : b ∈ procs) : (scan left b).shift ≤ 0 ∧ (scan left b).allowed writes calls := by
  induction procs with
  | nil => simp at hmem
  | cons p rest ih =>
    have ⟨hs₁, hs₂⟩ : (scan left p).shift ≤ 0 ∧ (tableScan left rest).shift ≤ 0 := by
      simpa [tableScan, merge, Int.max_le] using shift
    have ⟨⟨hw₁, hw₂⟩, ⟨hc₁, hc₂⟩, hu₁, hu₂⟩ :
        (MarginAtLeast writes (scan left p).writeMargin ∧ MarginAtLeast writes (tableScan left rest).writeMargin) ∧
        (MarginAtLeast calls (scan left p).callMargin ∧ MarginAtLeast calls (tableScan left rest).callMargin) ∧
        (scan left p).unitAdds = true ∧ (tableScan left rest).unitAdds = true := by
      simpa [tableScan, merge, Profile.allowed, margin_merge] using safe
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨hs₁, hw₁, hc₁, hu₁⟩
    · exact ih hs₂ ⟨hw₂, hc₂, hu₂⟩ hrest

/-- Check all procedures using one orientation and common margin bounds. -/
def checkGeometryTable (procs : List Body) : Bool :=
  accepts (tableScan false procs) || accepts (tableScan true procs)

private theorem accepts_table_sound {left : Bool} {procs : List Body}
    (accept : accepts (tableScan left procs) = true) {b : Body} (entry : b ∈ procs)
    {n : Nat} {c : Config} (run : StepN procs n ⟨Tape.zero, 0, b⟩ c)
    (halt : c.pending = []) : c.tape c.head ≤ (b.length : Int) ∧ -c.tape c.head ≤ (b.length : Int) := by
  obtain ⟨w, g, hshift, hnonneg, hpos, hs⟩ := accepted_margins accept
  have hprocs := tableScan_sound hshift hs
  have effect := return_effect hnonneg hprocs run halt (hprocs b entry).2
  exact blank_output_bound effect hpos

/-- In an accepted table, only direct writes of the entry procedure change the
    output. Its instruction count bounds the result in absolute value. -/
theorem checkGeometryTable_abs_sound {procs : List Body} (h : checkGeometryTable procs = true)
    {b : Body} (entry : b ∈ procs) {n : Nat} {c : Config} (run : StepN procs n ⟨Tape.zero, 0, b⟩ c)
    (halt : c.pending = []) : c.tape c.head ≤ (b.length : Int) ∧ -c.tape c.head ≤ (b.length : Int) := by
  rcases Bool.or_eq_true_iff.mp h with h | h <;> exact accepts_table_sound h entry run halt

theorem checkGeometryTable_sound {procs : List Body} (h : checkGeometryTable procs = true)
    {b : Body} (entry : b ∈ procs) {n : Nat} {c : Config} (run : StepN procs n ⟨Tape.zero, 0, b⟩ c)
    (halt : c.pending = []) : c.tape c.head ≤ (b.length : Int) :=
  (checkGeometryTable_abs_sound h entry run halt).1

end Promo.UpperGeometry
