import Promo.UpperEvenCore

namespace Promo.UpperEven

open SmallUpper (NoHalt)
open UpperCounter (signed)

/-!
Each body writes only at even addresses and makes two dynamic calls from odd
selectors. A call therefore either enters this body or skips on a zero guard.

A terminating invocation of a stationary variant preserves its head and the
cells behind it, measured in the direction of the first call. Its second call
tests the entry cell after a unit change. Starting from zero, that change
forces another invocation whose entry value has the same sign.

A terminating invocation of the drifting variant moves left and preserves all
cells at or left of its returned head. The second call then tests a decremented
counter in a prefix of nonpositive counters, starting from the blank tape.
The proof applies to both signs by measuring all counters with `signed`.
-/

private inductive Shape where
  | early (right : Bool)
  | late (drift : Bool)

private def stride (right : Bool) : Int := if right then 2 else -2

private def Shape.offset : Shape → Int
  | .early right => stride right
  | .late _ => 2

private def selectorMoves (right : Bool) : Body :=
  if right then [.move 1] else [.move (-1), .move (-1), .move (-1)]

private def Shape.prefix (s : Shape) (d : Int) : Body :=
  match s with
  | .early right => .add d :: selectorMoves right
  | .late _ => selectorMoves true

private def Shape.middle (s : Shape) (d : Int) : Body :=
  match s with
  | .early right => [.move 1, .add (-d)] ++ selectorMoves (!right)
  | .late _ => [.move 1, .add d, .move (-1), .move (-1), .add (-d), .move (-1)]

private def Shape.suffix (s : Shape) : Body :=
  match s with
  | .late true => [.move (-1)]
  | _ => [.move 1]

private def body (s : Shape) (d : Int) : Body :=
  s.prefix d ++ .dynCall 1 :: (s.middle d ++ .dynCall 1 :: s.suffix)

private def Shape.prepare (s : Shape) (d : Int) (t : Tape) (h : Int) : Tape :=
  match s with
  | .early _ => t.add h d
  | .late _ => t

private def Shape.update (s : Shape) (d : Int) (t : Tape) (h : Int) : Tape :=
  match s with
  | .early _ => t.add h (-d)
  | .late _ => (t.add h d).add (h - 2) (-d)

private def Shape.finish (s : Shape) (h : Int) : Int :=
  match s with
  | .late true => h - 2
  | _ => h

private theorem runSelector (p : List Body) (right : Bool) (t : Tape) (h : Int) (rest : Body) :
    StepN p (selectorMoves right).length ⟨t, h, selectorMoves right ++ rest⟩
      ⟨t, h + stride right - 1, rest⟩ := by
  cases right with
  | false =>
    change StepN p 3 ⟨t, h, .move (-1) :: .move (-1) :: .move (-1) :: rest⟩
      ⟨t, h + (-2) - 1, rest⟩
    rw [show h + (-2) - 1 = h + (-1) + (-1) + (-1) by omega]
    exact .tail rfl (.tail rfl (.single rfl))
  | true =>
    change StepN p 1 ⟨t, h, .move 1 :: rest⟩ ⟨t, h + 2 - 1, rest⟩
    rw [show h + 2 - 1 = h + 1 by omega]
    exact .single rfl

private theorem runPrefix (p : List Body) (s : Shape) (d : Int) (t : Tape) (h : Int) (rest : Body) :
    StepN p (s.prefix d).length ⟨t, h, s.prefix d ++ rest⟩
      ⟨s.prepare d t h, h + s.offset - 1, rest⟩ := by
  cases s with
  | early right => exact .tail rfl (runSelector p right (t.add h d) h rest)
  | late drift => exact runSelector p true t h rest

private theorem runMiddle (p : List Body) (s : Shape) (d : Int) (t : Tape) (h : Int) (rest : Body) :
    StepN p (s.middle d).length ⟨t, h - 1, s.middle d ++ rest⟩
      ⟨s.update d t h, h - s.offset - 1, rest⟩ := by
  have hr : h - 1 + 1 = h := by omega
  cases s with
  | early right =>
    have hoff : stride (!right) = - stride right := by cases right <;> decide
    have hsel := runSelector p (!right) (t.add h (-d)) h rest
    rw [hoff, ← Int.sub_eq_add_neg] at hsel
    refine .tail (c2 := ⟨t, h, .add (-d) :: (selectorMoves (!right) ++ rest)⟩) ?_ (.tail rfl hsel)
    simp [Shape.middle, step, hr]
  | late drift =>
    change StepN p 6 ⟨t, h - 1, .move 1 :: .add d :: .move (-1) :: .move (-1) ::
      .add (-d) :: .move (-1) :: rest⟩ ⟨(t.add h d).add (h - 2) (-d), h - 2 - 1, rest⟩
    rw [← show h + (-1) + (-1) + (-1) = h - 2 - 1 by omega,
      ← show h + (-1) + (-1) = h - 2 by omega]
    refine .tail (c2 := ⟨t, h, .add d :: .move (-1) :: .move (-1) :: .add (-d) :: .move (-1) :: rest⟩)
      ?_ (.tail rfl (.tail rfl (.tail rfl (.tail rfl (.single rfl)))))
    simp [step, hr]

private theorem runSuffix (p : List Body) (s : Shape) (t : Tape) (h : Int) :
    StepN p 1 ⟨t, h - 1, s.suffix⟩ ⟨t, s.finish h, []⟩ := by
  refine .single ?_
  cases s with
  | early right => simp [Shape.suffix, Shape.finish, step]
  | late drift =>
    cases drift <;> simp [Shape.suffix, Shape.finish, step]
    omega

private theorem Shape.offset_even (s : Shape) : s.offset % 2 = 0 := by
  cases s with
  | early right => cases right <;> decide
  | late drift => change (2 : Int) % 2 = 0; decide

private theorem Shape.prepare_blankOdd (s : Shape) (d : Int) {t : Tape} {h : Int}
    (ht : BlankOdd t) (hh : h % 2 = 0) : BlankOdd (s.prepare d t h) := by
  cases s with
  | early right => exact ht.add hh d
  | late drift => exact ht

private theorem Shape.update_blankOdd (s : Shape) (d : Int) {t : Tape} {h : Int}
    (ht : BlankOdd t) (hh : h % 2 = 0) : BlankOdd (s.update d t h) := by
  cases s with
  | early right => exact ht.add hh (-d)
  | late drift => exact (ht.add hh d).add (by omega) (-d)

/-- A completed body makes two conditional calls. Between them it updates only even cells. -/
private theorem splitBody {s : Shape} {d : Int} {t : Tape} {h : Int} {n : Nat} {e : Config}
    (hr : StepN [body s d] n ⟨t, h, body s d⟩ e) (he : e.pending = [])
    (ht : BlankOdd t) (hh : h % 2 = 0)
    (preserve : ∀ {k u j}, k < n → Returned (body s d) k (s.prepare d t h) (h + s.offset) u j →
      BlankOdd u ∧ j % 2 = 0) :
    ∃ k l u j v q, k < n ∧ l < n ∧
      Returned (body s d) k (s.prepare d t h) (h + s.offset) u j ∧
      Returned (body s d) l (s.update d u j) (j - s.offset) v q ∧ e = ⟨v, s.finish q, []⟩ := by
  have ho := s.offset_even
  obtain ⟨m, hm, hfirst⟩ := afterPrefix (runPrefix [body s d] s d t h _) hr he
  have hsel := s.prepare_blankOdd d ht hh (h + s.offset - 1) (by omega)
  obtain ⟨k, a, u, j, hk, hcall, ha⟩ := splitCall hsel hfirst he
  have ⟨hu, hj⟩ := preserve (by omega) hcall
  obtain ⟨b, hb, hsecond⟩ := afterPrefix (runMiddle [body s d] s d u j _) ha he
  have hsel' := s.update_blankOdd d hu hj (j - s.offset - 1) (by omega)
  obtain ⟨l, c, v, q, hl, hcall', hc⟩ := splitCall hsel' hsecond he
  obtain ⟨_, heq⟩ := StepN.halted_unique_steps hc he (runSuffix [body s d] s v q) rfl
  exact ⟨k, l, u, j, v, q, by omega, by omega, hcall, hcall', heq⟩

private def Behind (right : Bool) (h a : Int) : Prop := if right then a < h else h < a

private theorem Behind.ne {right : Bool} {h a : Int} (ha : Behind right h a) : a ≠ h := by
  cases right <;> simp [Behind] at ha <;> omega

private theorem Behind.shift {right : Bool} {h a : Int} (ha : Behind right h a) :
    Behind right (h + stride right) a := by
  cases right <;> simp [Behind, stride] at * <;> omega

private theorem Behind.entry (right : Bool) (h : Int) : Behind right (h + stride right) h := by
  cases right <;> simp [Behind, stride] <;> omega

private def Stationary (right : Bool) (t : Tape) (h : Int) (u : Tape) (j : Int) : Prop :=
  j = h ∧ ∀ a, Behind right h a → u a = t a

/-- Full drifting bodies move at least two cells left. An optional call can also
stay at its target, and either case preserves the tape through its returned head. -/
private def Shape.returnBound (s : Shape) (completed : Bool) (t : Tape) (h : Int)
    (u : Tape) (j : Int) : Prop :=
  match s with
  | .early right => Stationary right t h u j
  | .late false => Stationary true t h u j
  | .late true => j ≤ h - (if completed then 2 else 0) ∧ ∀ a, a ≤ j → u a = t a

private theorem Shape.returnBound_skip (s : Shape) (t : Tape) (h : Int) :
    s.returnBound false t h t h := by
  cases s with
  | early right => exact ⟨rfl, fun _ _ => rfl⟩
  | late drift => cases drift <;> simp [Shape.returnBound, Stationary]

private theorem Shape.returnBound_call {s : Shape} {t u : Tape} {h j : Int}
    (hb : s.returnBound true t h u j) : s.returnBound false t h u j := by
  cases s with
  | early right => exact hb
  | late drift =>
    cases drift
    · exact hb
    · obtain ⟨hj, hp⟩ := hb
      change j ≤ h - 2 at hj
      exact ⟨by change j ≤ h - 0; omega, hp⟩

private theorem Shape.finish_even (s : Shape) {h : Int} (hh : h % 2 = 0) :
    s.finish h % 2 = 0 := by
  cases s with
  | early right => exact hh
  | late drift => cases drift <;> simp [Shape.finish] <;> omega

private theorem Shape.finish_bound {s : Shape} {d : Int} {t u v : Tape} {h j q : Int}
    (first : s.returnBound false (s.prepare d t h) (h + s.offset) u j)
    (second : s.returnBound false (s.update d u j) (j - s.offset) v q) :
    s.returnBound true t h v (s.finish q) := by
  cases s with
  | early right =>
    obtain ⟨rfl, hfirst⟩ := first
    change Stationary right (u.add (h + stride right) (-d)) (h + stride right - stride right) v q at second
    rw [Int.add_sub_cancel] at second
    obtain ⟨rfl, hsecond⟩ := second
    refine ⟨rfl, fun a ha => ?_⟩
    rw [hsecond a ha, Tape.add_other _ ha.shift.ne, hfirst a ha.shift]
    exact Tape.add_other _ ha.ne _
  | late drift =>
    cases drift with
    | false =>
      obtain ⟨rfl, hfirst⟩ := first
      change Stationary true ((u.add (h + 2) d).add (h + 2 - 2) (-d)) (h + 2 - 2) v q at second
      rw [Int.add_sub_cancel] at second
      obtain ⟨rfl, hsecond⟩ := second
      refine ⟨rfl, fun a ha => ?_⟩
      have hne : a ≠ q + 2 := ha.shift.ne
      rw [hsecond a ha, Tape.add_other _ ha.ne, Tape.add_other _ hne, hfirst a ha.shift]
      rfl
    | true =>
      obtain ⟨hj, hfirst⟩ := first
      obtain ⟨hq, hsecond⟩ := second
      change j ≤ h + 2 - 0 at hj
      change q ≤ j - 2 - 0 at hq
      change q - 2 ≤ h - 2 ∧ ∀ a, a ≤ q - 2 → v a = t a
      refine ⟨by omega, fun a ha => ?_⟩
      rw [hsecond a (by omega)]
      change (u.add j d).add (j - 2) (-d) a = t a
      rw [Tape.add_other _ (by omega), Tape.add_other _ (by omega), hfirst a (by omega)]
      rfl

private def Shape.entry (s : Shape) (positive : Bool) (t : Tape) (h : Int) : Prop :=
  match s with
  | .early _ => 0 ≤ signed positive (t h)
  | .late false => signed positive (t h) ≤ 0
  | .late true => ∀ a, a ≤ h → signed positive (t a) ≤ 0

private theorem signed_neg_unit (positive : Bool) : signed positive (-(signed positive 1)) = -1 := by
  cases positive <;> decide

private theorem Shape.second_guard {s : Shape} {positive : Bool} {t u : Tape} {h j : Int}
    (he : s.entry positive t h)
    (first : s.returnBound false (s.prepare (signed positive 1) t h) (h + s.offset) u j) :
    s.entry positive (s.update (signed positive 1) u j) (j - s.offset) ∧
      s.update (signed positive 1) u j (j - s.offset) ≠ 0 := by
  cases s with
  | early right =>
    obtain ⟨rfl, hfirst⟩ := first
    have ha := Behind.entry right h
    change 0 ≤ signed positive (t h) at he
    have hv : signed positive ((u.add (h + stride right) (-(signed positive 1))) h) =
        signed positive (t h) + 1 := by
      rw [Tape.add_other _ ha.ne, hfirst h ha]
      simp [Shape.prepare, UpperCounter.signed_add]
    have hp : 0 < signed positive ((u.add (h + stride right) (-(signed positive 1))) h) := by omega
    let updated := u.add (h + stride right) (-(signed positive 1))
    change (0 ≤ signed positive (updated (h + stride right - stride right))) ∧
      updated (h + stride right - stride right) ≠ 0
    rw [Int.add_sub_cancel]
    refine ⟨Int.le_of_lt hp, fun hz => ?_⟩
    change u.add (h + stride right) (-(signed positive 1)) h = 0 at hz
    simp [hz] at hp
  | late drift =>
    cases drift with
    | false =>
      obtain ⟨rfl, hfirst⟩ := first
      have ha : Behind true (h + 2) h := Behind.entry true h
      change signed positive (t h) ≤ 0 at he
      let updated := (u.add (h + 2) (signed positive 1)).add (h + 2 - 2) (-(signed positive 1))
      change (signed positive (updated (h + 2 - 2)) ≤ 0) ∧ updated (h + 2 - 2) ≠ 0
      dsimp only [updated]
      rw [Int.add_sub_cancel]
      have hv : signed positive (((u.add (h + 2) (signed positive 1)).add h (-(signed positive 1))) h) =
          signed positive (t h) - 1 := by
        rw [Tape.add_self, Tape.add_other _ ha.ne, hfirst h ha]
        simp [Shape.prepare, UpperCounter.signed_add, signed_neg_unit, Int.sub_eq_add_neg]
      have hn : signed positive (((u.add (h + 2) (signed positive 1)).add h (-(signed positive 1))) h) < 0 := by
        omega
      refine ⟨Int.le_of_lt hn, fun hz => ?_⟩
      change (u.add (h + 2) (signed positive 1)).add h (-(signed positive 1)) h = 0 at hz
      rw [hz, UpperCounter.signed_zero] at hn
      omega
    | true =>
      obtain ⟨hj, hfirst⟩ := first
      change j ≤ h + 2 - 0 at hj
      let updated := (u.add j (signed positive 1)).add (j - 2) (-(signed positive 1))
      have hbounded {a : Int} (ha : a ≤ j - 2) : signed positive (u a) ≤ 0 := by
        rw [hfirst a (by omega)]
        exact he a (by omega)
      have hv : signed positive (updated (j - 2)) = signed positive (u (j - 2)) - 1 := by
        dsimp only [updated]
        rw [Tape.add_self, Tape.add_other _ (show j - 2 ≠ j by omega), UpperCounter.signed_add, signed_neg_unit]
        omega
      have hn : signed positive (updated (j - 2)) < 0 := by have := hbounded (a := j - 2) (by omega); omega
      change (∀ a, a ≤ j - 2 → signed positive (updated a) ≤ 0) ∧ updated (j - 2) ≠ 0
      refine ⟨fun a ha => ?_, fun hz => by simp [hz] at hn⟩
      by_cases hsame : a = j - 2
      · subst a
        exact Int.le_of_lt hn
      · change signed positive ((u.add j (signed positive 1)).add (j - 2) (-(signed positive 1)) a) ≤ 0
        rw [Tape.add_other _ hsame, Tape.add_other _ (by omega)]
        exact hbounded ha

private theorem bodyFacts (s : Shape) (positive : Bool) (n : Nat) {t : Tape} {h : Int} {e : Config}
    (hr : StepN [body s (signed positive 1)] n ⟨t, h, body s (signed positive 1)⟩ e)
    (he : e.pending = []) (ht : BlankOdd t) (hh : h % 2 = 0) :
    BlankOdd e.tape ∧ e.head % 2 = 0 ∧ s.returnBound true t h e.tape e.head ∧
      ¬s.entry positive t h := by
  let d := signed positive 1
  induction n using Nat.strongRecOn generalizing t h e with
  | ind n ih =>
    have callFacts {k : Nat} {t u : Tape} {h j : Int} (hk : k < n)
        (hc : Returned (body s d) k t h u j) (ht : BlankOdd t) (hh : h % 2 = 0) :
        BlankOdd u ∧ j % 2 = 0 ∧ s.returnBound false t h u j ∧ (s.entry positive t h → t h = 0) := by
      cases hc with
      | skipped hz => exact ⟨ht, hh, s.returnBound_skip t h, fun _ => hz⟩
      | entered hn hs =>
        obtain ⟨hu, hj, hb, hentry⟩ := ih _ hk hs rfl ht hh
        exact ⟨hu, hj, Shape.returnBound_call hb, fun entry => (hentry entry).elim⟩
    have firstFacts {k u j} (hk : k < n)
        (hc : Returned (body s d) k (s.prepare d t h) (h + s.offset) u j) :=
      callFacts hk hc (s.prepare_blankOdd d ht hh) (by have := s.offset_even; omega)
    obtain ⟨k, l, u, j, v, q, hk, hl, hfirst, hsecond, rfl⟩ :=
      splitBody hr he ht hh (fun hk hc => ⟨(firstFacts hk hc).1, (firstFacts hk hc).2.1⟩)
    obtain ⟨hu, hj, hb, _⟩ := firstFacts hk hfirst
    obtain ⟨hv, hq, hb', hzero⟩ := callFacts hl hsecond (s.update_blankOdd d hu hj)
      (by have := s.offset_even; omega)
    refine ⟨hv, s.finish_even hq, Shape.finish_bound hb hb', fun entry => ?_⟩
    obtain ⟨hentry, hnz⟩ := Shape.second_guard entry hb
    exact hnz (hzero hentry)

private theorem body_noHalt (s : Shape) (positive : Bool) :
    NoHalt [body s (signed positive 1)] ⟨Tape.zero, 0, body s (signed positive 1)⟩ := by
  intro n e hr he
  have hentry : s.entry positive Tape.zero 0 := by
    cases s with
    | early right => simp [Shape.entry, Tape.zero]
    | late drift => cases drift <;> simp [Shape.entry, Tape.zero]
  exact (bodyFacts s positive n hr he (fun _ _ => rfl) (by decide)).2.2.2 hentry

/-- The four even-address exceptions and the bodies obtained by reversing their writes. -/
def bodies : List Body :=
  [Shape.early false, Shape.early true, Shape.late false, Shape.late true].flatMap
    fun s => [body s 1, body s (-1)]

theorem noHalt_of_mem (b : Body) (hb : b ∈ bodies) : NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact body_noHalt s true
  · exact body_noHalt s false

end Promo.UpperEven
