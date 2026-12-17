import Promo.UpperSixCore

namespace Promo.UpperMulti

open SmallUpper

/-- Add one at the entry head, subtract one at the cell to its right, then call. -/
def rightTransferBody (early : Bool) : Body :=
  (if early then [.add 1] else []) ++ [.move 1, .add (-1), .move (-1)] ++
    (if early then [] else [.add 1]) ++ [.dynCall 1, .staticCall 1]

private theorem right_prefix (early : Bool) (t : Tape) (h : Int) (rest : Body) :
    StepN [sixMain (-1), rightTransferBody early] 4
      ⟨t, h, rightTransferBody early ++ rest⟩
      ⟨(t.add (h + 1) (-1)).add h 1, h, .dynCall 1 :: .staticCall 1 :: rest⟩ := by
  have hh : h + 1 + (-1 : Int) = h := by omega
  cases early
  · refine .tail rfl (.tail rfl (.tail (c2 := ⟨t.add (h + 1) (-1), h,
      .add 1 :: .dynCall 1 :: .staticCall 1 :: rest⟩) ?_ (.single rfl)))
    simp [step, hh]
  · have hc : (t.add h 1).add (h + 1) (-1) = (t.add (h + 1) (-1)).add h 1 :=
      Tape.add_comm t (by omega) 1 (-1)
    refine .tail rfl (.tail rfl (.tail rfl (.single ?_)))
    simp [step, hh, hc]

private theorem right_entry (early : Bool) {t : Tape} {h : Int} {rest : Body}
    (ht : t h < 0) (hright : ∀ a > h, t a ≤ 0) :
    NoHalt [sixMain (-1), rightTransferBody early]
      ⟨t, h, rightTransferBody early ++ rest⟩ := by
  let body := rightTransferBody early
  let p := [sixMain (-1), body]
  let I : Config → Prop := fun c =>
    ∃ t h rest, c = ⟨t, h, body ++ rest⟩ ∧ t h < 0 ∧ (∀ a > h, t a ≤ 0)
  refine @noHalt_of_invariant p I ?_ _ ⟨t, h, rest, rfl, ht, hright⟩
  intro c hc
  obtain ⟨t, h, rest, rfl, ht, hright⟩ := hc
  let t' := (t.add (h + 1) (-1)).add h 1
  have hd : h ≠ h + 1 := by omega
  have hhead : t' h = t h + 1 := by simp [t', Tape.add_other _ hd]
  have hnext : t' (h + 1) = t (h + 1) - 1 := by
    simp [t', Tape.add_other _ (Ne.symm hd), Int.sub_eq_add_neg]
  have hneg : t' (h + 1) < 0 := by
    have := hright (h + 1) (by omega)
    omega
  have hg : t' (h + 1) ≠ 0 := by omega
  have hcap {a : Int} (ha : h < a) : t' a ≤ 0 := by
    by_cases hn : a = h + 1
    · subst a
      omega
    · simpa [t', Tape.add_other _ hn, Tape.add_other _ (by omega : a ≠ h)] using hright a ha
  have hprefix := right_prefix early t h rest
  by_cases hz : t' h = 0
  · let t'' := t'.add (h + 1) (-1)
    let rest' := Instr.schedMove 1 :: Instr.staticCall 1 :: rest
    have hm : t'' (h + 1) < 0 := by
      simp [t'']
      omega
    have hm' : t'' (h + 1) ≠ 0 := by omega
    have hlast : StepN p 3 ⟨t', h, .dynCall 1 :: .staticCall 1 :: rest⟩
        ⟨t'', h + 1, body ++ rest'⟩ := by
      refine .tail (c2 := ⟨t', h + 1, sixMain (-1) ++ rest'⟩) ?_
        (.tail (c2 := ⟨t'', h + 1, .staticCall 1 :: rest'⟩) rfl (.single ?_))
      · simp [step, p, rest', hz, hg, getProc?]
      · simp [step, p, hm', getProc?]
    refine ⟨6, _, hprefix.trans hlast, ⟨t'', h + 1, rest', rfl, hm, ?_⟩⟩
    intro a ha
    change (t'.add (h + 1) (-1)) a ≤ 0
    rw [Tape.add_other _ (by omega : a ≠ h + 1)]
    exact hcap (by omega)
  · have hm : t' h < 0 := by omega
    have hneg : ¬0 ≤ t' h := by omega
    have hlast : StepN p 3 ⟨t', h, .dynCall 1 :: .staticCall 1 :: rest⟩
        ⟨t', h, body ++ rest⟩ := by
      refine .tail (c2 := ⟨t', h + 1, .schedMove 1 :: .staticCall 1 :: rest⟩) ?_
        (.tail (c2 := ⟨t', h, .staticCall 1 :: rest⟩) ?_ (.single ?_))
      · simp [step, hneg]
      · simp [step, Int.add_sub_cancel]
      · simp [step, p, hz, getProc?]
    exact ⟨6, _, hprefix.trans hlast, ⟨t', h, rest, rfl, hm, fun a ha => hcap ha⟩⟩

theorem rightTransfer_noHalt (early : Bool) :
    NoHalt [sixMain (-1), rightTransferBody early] ⟨Tape.zero, 0, sixMain (-1)⟩ := by
  apply noHalt_of_six_entry (by decide)
  intro n c hr hc
  have hv : Tape.zero.add 0 (-1) 0 < 0 := by decide
  have hblank : ∀ a > (0 : Int), Tape.zero.add 0 (-1) a ≤ 0 := by
    intro a ha
    simp [Tape.zero, Tape.add_other _ (by omega : a ≠ 0)]
  exact @right_entry early _ _ [] hv hblank n c (by simpa only [List.append_nil] using hr) hc

/-- Decrement and try a dynamic call. If it returns, move left and add twice
before the next static recursive call. -/
def leftTransferBody : Body := [.add (-1), .dynCall 1, .move (-1), .add 1, .add 1, .staticCall 1]

private def leftTail (rest : Body) : Body :=
  .move (-1) :: .add 1 :: .add 1 :: .staticCall 1 :: rest

private structure CapTape (cap : Int) (t : Tape) : Prop where
  nonnegative : ∀ a < cap, 0 ≤ t a
  blank : ∀ a > cap, t a = 0

private theorem CapTape.add {cap : Int} {t : Tape} (ht : CapTape cap t)
    {h delta : Int} (hh : h ≤ cap) (hv : h < cap → 0 ≤ t h + delta) :
    CapTape cap (t.add h delta) := by
  constructor
  · intro a ha
    by_cases he : a = h
    · subst a
      simpa using hv ha
    · simpa [Tape.add_other _ he] using ht.nonnegative a ha
  · intro a ha
    simpa [Tape.add_other _ (by omega : a ≠ h)] using ht.blank a ha

private def leftInvariant (cap : Int) (c : Config) : Prop :=
  ∃ t h rest, c = ⟨t, h, leftTransferBody ++ rest⟩ ∧ h ≤ cap ∧ t h ≠ 0 ∧ CapTape cap t

private theorem left_descend (delta : Int) {cap : Int} {t : Tape} {h : Int} {rest : Body}
    (hh : h ≤ cap) (ht : CapTape cap t) :
    ∃ k c, StepN [sixMain delta, leftTransferBody] (k + 1) ⟨t, h, leftTail rest⟩ c ∧
      leftInvariant cap c := by
  let hl := h + (-1 : Int)
  let t' := (t.add hl 1).add hl 1
  have hleft : hl < cap := by dsimp [hl]; omega
  have hv := ht.nonnegative hl hleft
  have hp : t' hl ≠ 0 := by simp [t']; omega
  have ht' : CapTape cap t' :=
    (ht.add (delta := 1) (by omega) (by omega)).add (by omega) (by simp; omega)
  have hs : step [sixMain delta, leftTransferBody] ⟨t', hl, .staticCall 1 :: rest⟩ =
      some ⟨t', hl, leftTransferBody ++ rest⟩ := by
    simp [step, hp, getProc?]
  refine ⟨3, ⟨t', hl, leftTransferBody ++ rest⟩, ?_, ⟨t', hl, rest, rfl, by omega, hp, ht'⟩⟩
  exact .tail rfl (.tail rfl (.tail rfl (.single hs)))

private theorem left_entry (delta : Int) (hdelta : -1 ≤ delta)
    {cap : Int} {c : Config} (hc : leftInvariant cap c) :
    NoHalt [sixMain delta, leftTransferBody] c := by
  let p := [sixMain delta, leftTransferBody]
  refine @noHalt_of_invariant p (leftInvariant cap) ?_ c hc
  intro c hc
  obtain ⟨t, h, rest, rfl, hh, hn, ht⟩ := hc
  let next := leftTail rest
  let t' := t.add h (-1)
  have ht' : CapTape cap t' := ht.add hh (by
    intro hlt
    have := ht.nonnegative h hlt
    omega)
  have hstart : StepN p 1 ⟨t, h, leftTransferBody ++ rest⟩ ⟨t', h, .dynCall 1 :: next⟩ :=
    .single rfl
  have hreturn : step p ⟨t', h + 1, .schedMove 1 :: next⟩ = some ⟨t', h, next⟩ := by
    simp [step, Int.add_sub_cancel]
  have hdesc (u : Tape) (hu : CapTape cap u) {k : Nat}
      (hr : StepN p k ⟨t', h, .dynCall 1 :: next⟩ ⟨u, h, next⟩) :
      ∃ l d, StepN p (l + 1) ⟨t, h, leftTransferBody ++ rest⟩ d ∧ leftInvariant cap d := by
    obtain ⟨j, d, hj, hd⟩ := left_descend delta (rest := rest) hh hu
    exact ⟨1 + k + j, d, by simpa only [Nat.add_assoc] using (hstart.trans hr).trans hj, hd⟩
  by_cases hg : t' (h + 1) = 0
  · have hs : StepN p 2 ⟨t', h, .dynCall 1 :: next⟩ ⟨t', h, next⟩ :=
      .tail (c2 := ⟨t', h + 1, .schedMove 1 :: next⟩) (by simp [step, hg]) (.single hreturn)
    exact hdesc t' ht' hs
  · have hbound : h + 1 ≤ cap := by
      by_cases hp : h + 1 ≤ cap
      · exact hp
      · exact (hg (ht'.blank (h + 1) (by omega))).elim
    by_cases hz : t' h = 0
    · let u := t'.add (h + 1) delta
      let cont := Instr.schedMove 1 :: next
      have hu : CapTape cap u := ht'.add hbound (by
        intro hlt
        have := ht'.nonnegative (h + 1) hlt
        omega)
      have hdyn : StepN p 2 ⟨t', h, .dynCall 1 :: next⟩ ⟨u, h + 1, .staticCall 1 :: cont⟩ :=
        .tail (c2 := ⟨t', h + 1, sixMain delta ++ cont⟩)
          (by simp [step, p, cont, hg, hz, getProc?]) (.single rfl)
      by_cases hu0 : u (h + 1) = 0
      · have hb : StepN p 2 ⟨u, h + 1, .staticCall 1 :: cont⟩ ⟨u, h, next⟩ :=
          .tail (c2 := ⟨u, h + 1, cont⟩) (by simp [step, hu0])
            (.single (by simp [step, cont, Int.add_sub_cancel]))
        exact hdesc u hu (hdyn.trans hb)
      · have hb : StepN p 1 ⟨u, h + 1, .staticCall 1 :: cont⟩
          ⟨u, h + 1, leftTransferBody ++ cont⟩ :=
          .single (by simp [step, hu0, p, getProc?])
        exact ⟨3, _, hstart.trans (hdyn.trans hb), ⟨u, h + 1, cont, rfl, hbound, hu0, hu⟩⟩
    · by_cases h1 : t' h = 1
      · let cont := Instr.schedMove 1 :: next
        have hdyn : StepN p 1 ⟨t', h, .dynCall 1 :: next⟩
            ⟨t', h + 1, leftTransferBody ++ cont⟩ :=
          .single (by simp [step, p, cont, hg, h1, getProc?])
        exact ⟨1, _, hstart.trans hdyn, ⟨t', h + 1, cont, rfl, hbound, hg, ht'⟩⟩
      · have hskip : step p ⟨t', h, .dynCall 1 :: next⟩ =
            some ⟨t', h + 1, .schedMove 1 :: next⟩ := by
          by_cases hpos : 0 ≤ t' h
          · have habsent : getProc? p (t' h).toNat = none := by
              simp [p, getProc?]
              omega
            simp [step, hg, hpos, habsent]
          · simp [step, hg, hpos]
        exact hdesc t' ht' (.tail hskip (.single hreturn))

theorem leftTransfer_noHalt (delta : Int) (hdelta : -1 ≤ delta) (hne : delta ≠ 0) :
    NoHalt [sixMain delta, leftTransferBody] ⟨Tape.zero, 0, sixMain delta⟩ := by
  let t := Tape.zero.add 0 delta
  have ht : CapTape 0 t := by
    constructor
    · intro a ha
      simp [t, Tape.zero, Tape.add_other _ (by omega : a ≠ 0)]
    · intro a ha
      simp [t, Tape.zero, Tape.add_other _ (by omega : a ≠ 0)]
  apply noHalt_of_six_entry hne
  intro n c hr hc
  have hi : leftInvariant 0 ⟨t, 0, leftTransferBody⟩ :=
    ⟨t, 0, [], rfl, by omega, by simpa [t, Tape.zero] using hne, ht⟩
  exact left_entry delta hdelta hi hr hc

end Promo.UpperMulti
