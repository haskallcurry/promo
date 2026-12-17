import Promo.Shortcuts
import Promo.SmallUpper

namespace Promo.UpperCounter

open SmallUpper (NoHalt)

def signed (positive : Bool) (x : Int) : Int :=
  if positive then x else -x

@[simp] theorem signed_zero (positive : Bool) : signed positive 0 = 0 := by
  cases positive <;> rfl

@[simp] theorem signed_involutive (positive : Bool) (x : Int) :
    signed positive (signed positive x) = x := by
  cases positive <;> simp [signed]

@[simp] theorem signed_eq_zero (positive : Bool) (x : Int) :
    signed positive x = 0 ↔ x = 0 := by
  cases positive <;> simp [signed]

theorem signed_add (positive : Bool) (x y : Int) :
    signed positive (x + y) = signed positive x + signed positive y := by
  cases positive <;> simp [signed, Int.neg_add]

/-- The head and its right neighbor store nonnegative counters in the selected sign.
The preceding cell and all cells beyond the right neighbor are blank. -/
private structure Entry (positive : Bool) (t : Tape) (h : Int) : Prop where
  leftBlank : t (h - 1) = 0
  headNonneg : 0 ≤ signed positive (t h)
  rightNonneg : 0 ≤ signed positive (t (h + 1))
  beyondBlank : ∀ a, h + 1 < a → t a = 0
  rightBlank : t h = 0 → t (h + 1) = 0

private theorem Entry.blank (positive : Bool) (h : Int) : Entry positive Tape.zero h := by
  constructor <;> simp [Tape.zero]

private theorem Entry.toRight {positive : Bool} {t : Tape} {h : Int}
    (hh : t h = 0) (hr : 0 ≤ signed positive (t (h + 1)))
    (hb : ∀ a, h + 1 < a → t a = 0) : Entry positive t (h + 1) := by
  have hz : t (h + 1 + 1) = 0 := hb _ (by omega)
  exact ⟨by simpa using hh, hr, by simp [hz], fun a ha => hb a (by omega), fun _ => hz⟩

theorem call {body : Body} {t : Tape} {h : Int} {n : Nat} {rest : Body}
    (hk : t h = 0) (hg : t (h + n) ≠ 0) :
    step [body] ⟨t, h, .dynCall n :: rest⟩ =
      some ⟨t, h + n, body ++ .schedMove n :: rest⟩ := by
  simp [step, hk, hg, getProc?]

theorem skipCall {body : Body} {t : Tape} {h : Int} {n : Nat} (rest : Body)
    (hskip : t (h + n) = 0 ∨ t h ≠ 0) :
    StepN [body] 2 ⟨t, h, .dynCall n :: rest⟩ ⟨t, h, rest⟩ := by
  have hs : step [body] ⟨t, h, .dynCall n :: rest⟩ =
      some ⟨t, h + n, .schedMove n :: rest⟩ := by
    rcases hskip with hz | hn
    · simp [step, hz]
    · by_cases hk : 0 ≤ t h
      · have hk' : 1 ≤ (t h).toNat := by omega
        have habsent : getProc? [body] (t h).toNat = none :=
          List.getElem?_eq_none (by simpa using hk')
        simp [step, hk, habsent]
      · simp [step, hk]
  exact .tail hs (.single (by simp [step]))

/-- A finite execution to a non-halting configuration rules out a halt from its start. -/
theorem noHalt_after {p : List Body} {c d : Config} {m : Nat}
    (hrun : StepN p m c d) (hn : NoHalt p d) : NoHalt p c := by
  intro n e hhalt hpend
  induction hrun generalizing n with
  | refl _ => exact hn hhalt hpend
  | tail hstep _ ih =>
    cases hhalt with
    | refl => simp [StepN.halting_step_none hpend] at hstep
    | tail hstep' hhalt =>
      rw [hstep] at hstep'
      cases hstep'
      exact ih hn hhalt

private theorem callFromLeft {body : Body} {t : Tape} {h : Int} (rest : Body)
    (hl : t (h - 1) = 0) (hh : t h ≠ 0) :
    StepN [body] 2 ⟨t, h, .move (-1) :: .dynCall 1 :: rest⟩
      ⟨t, h, body ++ .schedMove 1 :: rest⟩ := by
  have hr : h + (-1) + (1 : Nat) = h := by omega
  have hc := call (body := body) (rest := rest) (n := 1)
    (by simpa [Int.sub_eq_add_neg] using hl) (by rwa [hr])
  rw [hr] at hc
  exact .tail rfl (.single hc)

private theorem skipFromLeft {body : Body} {t : Tape} {h : Int} (rest : Body)
    (hh : t h = 0) :
    StepN [body] 4 ⟨t, h, .move (-1) :: .dynCall 1 :: .move 1 :: rest⟩ ⟨t, h, rest⟩ := by
  have hr : h + (-1) + (1 : Nat) = h := by omega
  have hs := skipCall (body := body) (t := t) (h := h + (-1)) (n := 1) (.move 1 :: rest)
    (Or.inl (by rwa [hr]))
  exact .tail rfl (hs.trans (.single (by simp [step, show h + (-1) + 1 = h by omega])))

private def transferTail (leftFirst : Bool) : Body :=
  if leftFirst then [.move (-1), .dynCall 1, .move 1, .dynCall 1]
  else [.dynCall 1, .move (-1), .dynCall 1]

private def transferCalls (positive leftFirst : Bool) : Body :=
  .dynCall 1 :: .add (signed positive (-1)) :: transferTail leftFirst

/-- Once a right-hand increment is followed by the transfer calls, every invocation
enters another invocation. A zero counter selects the right neighbor. A positive
counter is decremented and then selects either the right neighbor or itself. -/
private theorem noHalt_of_transfer {positive leftFirst : Bool} {pulse suffix : Body} {amount : Int}
    (hamount : 0 < amount)
    (hpulse : ∀ t h, Entry positive t h →
      Steps [pulse ++ transferCalls positive leftFirst ++ suffix] ⟨t, h, pulse⟩
        ⟨t.add (h + 1) (signed positive amount), h, []⟩)
    {t : Tape} {h : Int} (he : Entry positive t h) (rest : Body) :
    NoHalt [pulse ++ transferCalls positive leftFirst ++ suffix]
      ⟨t, h, (pulse ++ transferCalls positive leftFirst ++ suffix) ++ rest⟩ := by
  let body := pulse ++ transferCalls positive leftFirst ++ suffix
  let I (c : Config) : Prop := Entry positive c.tape c.head ∧ ∃ tail, c.pending = body ++ tail
  refine @SmallUpper.noHalt_of_invariant [body] I ?_ ⟨t, h, body ++ rest⟩ ⟨he, ⟨rest, rfl⟩⟩
  rintro ⟨t, h, pending⟩ ⟨he, tail, hpending⟩
  change Entry positive t h at he
  change pending = body ++ tail at hpending
  subst pending
  let cont := suffix ++ tail
  let afterDec := transferTail leftFirst ++ cont
  let afterA := .add (signed positive (-1)) :: afterDec
  let u := t.add (h + 1) (signed positive amount)
  let v := u.add h (signed positive (-1))
  obtain ⟨k, hpre⟩ := hpulse t h he
  have hprefix : StepN [body] k ⟨t, h, body ++ tail⟩ ⟨u, h, .dynCall 1 :: afterA⟩ := by
    simpa [body, transferCalls, afterA, afterDec, cont, List.append_assoc] using
      hpre.frame (transferCalls positive leftFirst ++ cont)
  have huh : u h = t h := Tape.add_other _ (by omega) _
  have hurd : signed positive (u (h + 1)) = signed positive (t (h + 1)) + amount := by
    simp [u, signed_add]
  have hur : 0 < signed positive (u (h + 1)) := by
    rw [hurd]
    exact Int.add_pos_of_nonneg_of_pos he.rightNonneg hamount
  have hunz : u (h + 1) ≠ 0 := by
    intro hz
    simp [hz] at hur
  have hub (a : Int) (ha : h + 1 < a) : u a = 0 :=
    (Tape.add_other _ (by omega) _).trans (he.beyondBlank a ha)
  by_cases hh : t h = 0
  · have hc := call (body := body) (rest := afterA) (huh.trans hh) (n := 1) (by simpa using hunz)
    exact ⟨k, _, hprefix.trans (StepN.single hc), Entry.toRight (huh.trans hh)
      (Int.le_of_lt hur) hub, ⟨_, rfl⟩⟩
  · have hskipA := skipCall (body := body) afterA (n := 1)
      (Or.inr (show u h ≠ 0 by simpa [huh] using hh))
    have hdec : StepN [body] 1 ⟨u, h, afterA⟩ ⟨v, h, afterDec⟩ := .single rfl
    have hdecrement := (hprefix.trans hskipA).trans hdec
    have hvr : v (h + 1) = u (h + 1) := Tape.add_other _ (by omega) _
    have hvb (a : Int) (ha : h + 1 < a) : v a = 0 :=
      (Tape.add_other _ (by omega) _).trans (hub a ha)
    by_cases hz : v h = 0
    · have hright (rest : Body) := call (body := body) (rest := rest) hz (n := 1)
        (by simpa [hvr] using hunz)
      have hnext := Entry.toRight hz (by simpa [hvr] using Int.le_of_lt hur) hvb
      cases leftFirst with
      | false =>
        exact ⟨k + 3, _, hdecrement.trans (StepN.single (hright (.move (-1) :: .dynCall 1 :: cont))),
          hnext, ⟨_, rfl⟩⟩
      | true =>
        have hskip := skipFromLeft (body := body) (.dynCall 1 :: cont) hz
        exact ⟨k + 7, _, (hdecrement.trans hskip).trans (StepN.single (hright cont)),
          hnext, ⟨_, rfl⟩⟩
    · have hleft : v (h - 1) = 0 := by
        simpa [v, u, Tape.add, show h - 1 ≠ h by omega, show h - 1 ≠ h + 1 by omega]
          using he.leftBlank
      have hnext : Entry positive v h := by
        refine ⟨hleft, ?_, ?_, hvb, fun he => (hz he).elim⟩
        · have hd : signed positive (v h) = signed positive (t h) - 1 := by
            simp [v, huh, signed_add, Int.sub_eq_add_neg]
          have hnn := he.headNonneg
          have hnz : signed positive (t h) ≠ 0 := by simpa using hh
          omega
        · simpa [hvr] using Int.le_of_lt hur
      cases leftFirst with
      | false =>
        have hskip := skipCall (body := body) (.move (-1) :: .dynCall 1 :: cont) (n := 1) (Or.inr hz)
        exact ⟨k + 6, _, (hdecrement.trans hskip).trans (callFromLeft cont hleft hz),
          hnext, ⟨_, rfl⟩⟩
      | true =>
        exact ⟨k + 4, _, hdecrement.trans (callFromLeft (.move 1 :: .dynCall 1 :: cont) hleft hz),
          hnext, ⟨_, rfl⟩⟩

private theorem noHalt_of_transfer_blank {positive leftFirst : Bool} {pulse suffix : Body}
    {amount : Int} (hamount : 0 < amount)
    (hpulse : ∀ t h, Entry positive t h →
      Steps [pulse ++ transferCalls positive leftFirst ++ suffix] ⟨t, h, pulse⟩
        ⟨t.add (h + 1) (signed positive amount), h, []⟩) :
    NoHalt [pulse ++ transferCalls positive leftFirst ++ suffix]
      ⟨Tape.zero, 0, pulse ++ transferCalls positive leftFirst ++ suffix⟩ := by
  have hr : NoHalt [pulse ++ transferCalls positive leftFirst ++ suffix]
      ⟨Tape.zero, 0, (pulse ++ transferCalls positive leftFirst ++ suffix) ++ []⟩ :=
    noHalt_of_transfer hamount hpulse (Entry.blank positive 0) []
  rwa [List.append_nil] at hr

private def pulse (positive : Bool) (count : Nat) : Body :=
  .move 1 :: List.replicate count (.add (signed positive 1)) ++ [.move (-1)]

/-- The counter program adds `count` to the right neighbor and transfers control using
its three dynamic calls. Any `suffix` is deferred by the calls. -/
def body (positive : Bool) (count : Nat) (suffix : Body) (leftFirst : Bool := false) : Body :=
  pulse positive count ++ transferCalls positive leftFirst ++ suffix

private theorem signedAdds (p : List Body) (positive : Bool) (n : Nat) (t : Tape) (h : Int)
    (rest : Body) :
    Steps p ⟨t, h, List.replicate n (.add (signed positive 1)) ++ rest⟩
      ⟨t.add h (signed positive n), h, rest⟩ := by
  cases positive with
  | false => simpa [signed] using Steps.sub_ones p n t h rest
  | true => simpa [signed] using Steps.add_ones p n t h rest

private theorem pulse_steps (p : List Body) (positive : Bool) (count : Nat) (t : Tape) (h : Int) :
    Steps p ⟨t, h, pulse positive count⟩ ⟨t.add (h + 1) (signed positive count), h, []⟩ := by
  apply Steps.trans (Steps.move_step t h 1 _)
  apply Steps.trans (signedAdds _ positive count t (h + 1) [.move (-1)])
  simpa [show h + 1 + (-1) = h by omega] using
    Steps.move_step (procs := p) (t.add (h + 1) (signed positive count)) (h + 1) (-1) []

/-- A positive increment is enough for divergence, independently of the trailing code. -/
theorem noHalt (positive : Bool) {count : Nat} (hc : 0 < count) (suffix : Body)
    (leftFirst : Bool := false) :
    NoHalt [body positive count suffix leftFirst] ⟨Tape.zero, 0, body positive count suffix leftFirst⟩ :=
  noHalt_of_transfer_blank (by omega : 0 < (count : Int))
    (fun t h _ => pulse_steps _ positive count t h)

/-- A leading call is skipped on entry. If the selector is zero, the guard is blank. -/
theorem noHalt_leading_call (positive : Bool) {count : Nat} (hc : 0 < count) (suffix : Body) :
    let b := .dynCall 1 :: body positive count suffix
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  let start := .dynCall 1 :: pulse positive count
  change NoHalt [start ++ transferCalls positive false ++ suffix]
    ⟨Tape.zero, 0, start ++ transferCalls positive false ++ suffix⟩
  refine noHalt_of_transfer_blank (by omega : 0 < (count : Int)) ?_
  intro t h he
  have hskip : t (h + (1 : Nat)) = 0 ∨ t h ≠ 0 := by
    by_cases hz : t h = 0
    · exact Or.inl (he.rightBlank hz)
    · exact Or.inr hz
  exact (show Steps _ ⟨t, h, start⟩ ⟨t, h, pulse positive count⟩ from
    ⟨2, skipCall _ hskip⟩).trans (pulse_steps _ positive count t h)

private def rightCallPulse (positive : Bool) (before after : Nat) : Body :=
  .move 1 :: List.replicate before (.add (signed positive 1)) ++
    (.dynCall 1 :: List.replicate after (.add (signed positive 1)) ++ [.move (-1)])

def rightCallBody (positive : Bool) (before after : Nat) (suffix : Body) : Body :=
  rightCallPulse positive before after ++ transferCalls positive false ++ suffix

/-- A call inserted among the right-hand additions always sees a blank guard. -/
theorem noHalt_right_call (positive : Bool) {before after : Nat} (hc : 0 < before + after)
    (suffix : Body) :
    NoHalt [rightCallBody positive before after suffix]
      ⟨Tape.zero, 0, rightCallBody positive before after suffix⟩ := by
  refine noHalt_of_transfer_blank (by omega : 0 < ((before + after : Nat) : Int)) ?_
  intro t h he
  let b := rightCallBody positive before after suffix
  let rest : Body := List.replicate after (.add (signed positive 1)) ++ [.move (-1)]
  let u := t.add (h + 1) (signed positive before)
  let v := u.add (h + 1) (signed positive after)
  have hblank : u (h + 1 + (1 : Nat)) = 0 :=
    (Tape.add_other _ (by omega) _).trans (he.beyondBlank _ (by omega))
  have hskip : Steps [b] ⟨u, h + 1, .dynCall 1 :: rest⟩ ⟨u, h + 1, rest⟩ :=
    ⟨2, skipCall rest (n := 1) (Or.inl hblank)⟩
  have hmove : Steps [b] ⟨v, h + 1, [.move (-1)]⟩ ⟨v, h, []⟩ := by
    simpa [show h + 1 + (-1) = h by omega] using Steps.move_step v (h + 1) (-1) []
  have hsum : v = t.add (h + 1) (signed positive ((before + after : Nat) : Int)) := by
    simp [v, u, Tape.add_add_self, Int.natCast_add, signed_add]
  rw [← hsum]
  exact (Steps.move_step t h 1 _).trans ((signedAdds _ positive before t (h + 1) _).trans
    (hskip.trans ((signedAdds _ positive after u (h + 1) _).trans hmove)))

theorem noHalt_pos :
    let b := parseBody (filterSymbols ">++<@-@<@")
    NoHalt [b] ⟨Tape.zero, 0, b⟩ :=
  noHalt true (by decide : 0 < 2) []

theorem noHalt_neg :
    let b := parseBody (filterSymbols ">--<@+@<@")
    NoHalt [b] ⟨Tape.zero, 0, b⟩ :=
  noHalt false (by decide : 0 < 2) []

/-- The predecessor is the leftmost counter. A nonzero predecessor requires a
nonzero head counter. The tape stays nonnegative in the selected sign. -/
private structure PredecessorEntry (positive : Bool) (t : Tape) (h : Int) : Prop where
  nonneg : ∀ a, 0 ≤ signed positive (t a)
  blank : ∀ a, a < h - 1 → t a = 0
  occupied : t (h - 1) ≠ 0 → t h ≠ 0

private def predecessorTail (backward : Bool) : Body :=
  if backward then [.dynCall 1, .move (-1), .dynCall 1] else [.move (-1), .dynCall 2]

/-- Add to the right neighbor, and then call it or decrement the left neighbor. -/
def predecessorBody (positive backward : Bool) : Body :=
  [.move 1, .add (signed positive 1), .move (-1), .move (-1), .dynCall 2,
    .add (signed positive (-1))] ++ predecessorTail backward

private theorem callFromPredecessor {body : Body} {t : Tape} {h : Int} {n : Nat}
    (rest : Body) (hl : t (h - 1 + (-1)) = 0) (hh : t (h - 1 + (-1) + n) ≠ 0) :
    StepN [body] 2 ⟨t, h - 1, .move (-1) :: .dynCall n :: rest⟩
      ⟨t, h - 1 + (-1) + n, body ++ .schedMove n :: rest⟩ :=
  .tail rfl (.single (call hl hh))

/-- The predecessor transfer preserves a region of nonnegative counters and
continues calling. After the decrement it can call the current counter from its
left, or call the predecessor while the predecessor itself is still nonzero. -/
theorem noHalt_predecessor (positive backward : Bool) :
    let b := predecessorBody positive backward
    NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  let b := predecessorBody positive backward
  let I (c : Config) : Prop := PredecessorEntry positive c.tape c.head ∧
    ∃ tail, c.pending = b ++ tail
  refine @SmallUpper.noHalt_of_invariant [b] I ?_ ⟨Tape.zero, 0, b⟩
    ⟨by constructor <;> simp [Tape.zero], ⟨[], by simp⟩⟩
  rintro ⟨t, h, pending⟩ ⟨he, tail, hpending⟩
  change PredecessorEntry positive t h at he
  change pending = b ++ tail at hpending
  subst pending
  let u := t.add (h + 1) (signed positive 1)
  let v := u.add (h - 1) (signed positive (-1))
  let rest := predecessorTail backward ++ tail
  let afterA := .add (signed positive (-1)) :: rest
  have hprefix : StepN [b] 4 ⟨t, h, b ++ tail⟩ ⟨u, h - 1, .dynCall 2 :: afterA⟩ := by
    have hbody : b ++ tail =
        .move 1 :: .add (signed positive 1) :: .move (-1) :: .move (-1) :: .dynCall 2 :: afterA := by
      simp [b, predecessorBody, afterA, rest]
    rw [hbody]
    exact .tail rfl (.tail rfl (.tail rfl (.single (by
      simp [step, u, show h + 1 + (-1) + (-1) = h - 1 by omega]))))
  have hu_nonneg (a : Int) : 0 ≤ signed positive (u a) := by
    by_cases ha : a = h + 1
    · subst a
      simp only [u, Tape.add_self, signed_add, signed_involutive]
      have hnn := he.nonneg (h + 1)
      omega
    · simpa [u, Tape.add_other _ ha] using he.nonneg a
  have hu_right : u (h + 1) ≠ 0 := by
    intro hz
    have hsum : signed positive (u (h + 1)) = signed positive (t (h + 1)) + 1 := by
      simp [u, signed_add]
    rw [hz, signed_zero] at hsum
    have hnn := he.nonneg (h + 1)
    omega
  have hu_pred : u (h - 1) = t (h - 1) := Tape.add_other _ (by omega) _
  have hu_head : u h = t h := Tape.add_other _ (by omega) _
  have hu_blank (a : Int) (ha : a < h - 1) : u a = 0 :=
    (Tape.add_other _ (by omega) _).trans (he.blank a ha)
  by_cases hz : u (h - 1) = 0
  · have hh : h - 1 + (2 : Nat) = h + 1 := by omega
    have hc := call (body := b) (rest := afterA) hz (n := 2) (by rwa [hh])
    rw [hh] at hc
    have hnext : PredecessorEntry positive u (h + 1) := by
      refine ⟨hu_nonneg, ?_, fun _ => hu_right⟩
      intro a ha
      by_cases heq : a = h - 1
      · simpa [heq] using hz
      · exact hu_blank a (by omega)
    exact ⟨4, _, hprefix.trans (StepN.single hc), hnext, ⟨_, rfl⟩⟩
  · have hskipA := skipCall (body := b) afterA (n := 2) (Or.inr hz)
    have hdec : StepN [b] 1 ⟨u, h - 1, afterA⟩ ⟨v, h - 1, rest⟩ := .single rfl
    have hdecrement := (hprefix.trans hskipA).trans hdec
    have hv_nonneg (a : Int) : 0 ≤ signed positive (v a) := by
      by_cases ha : a = h - 1
      · subst a
        simp only [v, Tape.add_self, signed_add, signed_involutive]
        have hnn := hu_nonneg (h - 1)
        have hnz : signed positive (u (h - 1)) ≠ 0 := by simpa using hz
        omega
      · simpa [v, Tape.add_other _ ha] using hu_nonneg a
    have hv_blank (a : Int) (ha : a < h - 1) : v a = 0 :=
      (Tape.add_other _ (by omega) _).trans (hu_blank a ha)
    have hv_head : v h ≠ 0 := by
      rw [show v h = u h from Tape.add_other _ (by omega) _, hu_head]
      exact he.occupied (by simpa [hu_pred] using hz)
    have hleft : v (h - 1 + (-1)) = 0 := hv_blank _ (by omega)
    have hcurrent : PredecessorEntry positive v h := ⟨hv_nonneg, hv_blank, fun _ => hv_head⟩
    cases backward with
    | false =>
      have hdest : h - 1 + (-1) + (2 : Nat) = h := by omega
      have hfinish := callFromPredecessor (body := b) (n := 2) tail hleft (by rwa [hdest])
      rw [hdest] at hfinish
      exact ⟨8, _, hdecrement.trans hfinish, hcurrent, ⟨_, rfl⟩⟩
    | true =>
      by_cases hz' : v (h - 1) = 0
      · have hdest : h - 1 + (1 : Nat) = h := by omega
        have hfinish := call (body := b) (rest := .move (-1) :: .dynCall 1 :: tail)
          (n := 1) hz' (by rwa [hdest])
        rw [hdest] at hfinish
        exact ⟨7, _, hdecrement.trans (StepN.single hfinish), hcurrent, ⟨_, rfl⟩⟩
      · have hskip := skipCall (body := b) (.move (-1) :: .dynCall 1 :: tail) (n := 1) (Or.inr hz')
        have hdest : h - 1 + (-1) + (1 : Nat) = h - 1 := by omega
        have hfinish := callFromPredecessor (body := b) (n := 1) tail hleft (by rwa [hdest])
        rw [hdest] at hfinish
        have hnext : PredecessorEntry positive v (h - 1) :=
          ⟨hv_nonneg, fun a ha => hv_blank a (by omega), fun _ => hz'⟩
        exact ⟨10, _, (hdecrement.trans hskip).trans hfinish, hnext, ⟨_, rfl⟩⟩

end Promo.UpperCounter
