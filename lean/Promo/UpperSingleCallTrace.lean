import Promo.UpperSingleCallLinear
import Promo.UpperEvenCore

namespace Promo.UpperSingleCall

def body (a : Body) (u : Nat) (b : Body) : Body := a ++ .dynCall u :: b

def descent (a : Body) (u : Nat) : Int := (profile a).shift + u

def returnSpacing (b : Body) (u : Nat) : Int := (profile b).shift - u

def prefixTape (a : Body) (u : Nat) (t : Tape) (h : Int) (count : Nat) : Tape :=
  fun q => t q + repeatedWrites (profile a).writes h (descent a u) count q

def selector (a : Body) (u : Nat) (h : Int) (count : Nat) : Int :=
  h + (count : Int) * descent a u - u

def Enters (t : Tape) (h : Int) (u : Nat) : Prop := t h = 0 ∧ t (h + u) ≠ 0

theorem prefixTape_one (a : Body) (u : Nat) (t : Tape) (h : Int) :
    prefixTape a u t h 1 = applyWrites (profile a).writes t h := by
  funext q
  simp [prefixTape, repeatedWrites, applyWrites]

theorem selector_one (a : Body) (u : Nat) (h : Int) : selector a u h 1 = h + (profile a).shift := by
  simp [selector, descent]
  omega

private theorem prefixTape_succ (a : Body) (u : Nat) (t : Tape) (h : Int) (n : Nat) :
    prefixTape a u t h (n + 1) =
      prefixTape a u (applyWrites (profile a).writes t h) (h + descent a u) n := by
  funext q
  simp [prefixTape, repeatedWrites, applyWrites, Int.add_assoc]

private theorem selector_succ (a : Body) (u : Nat) (h : Int) (n : Nat) :
    selector a u h (n + 1) = selector a u (h + descent a u) n := by
  simp only [selector, Int.natCast_succ, Int.add_mul, Int.one_mul]
  omega

/-- Positive activation count and the two phases of a completed single-call run.
All prefixes run before any suffix. Suffixes start at the last selector, then
advance by the suffix displacement minus the scheduled return offset. -/
structure Trace (a b : Body) (u : Nat) (t : Tape) (h : Int) (count : Nat) (e : Config) : Prop where
  positive : 0 < count
  entered : ∀ i, 0 < i → i < count → Enters (prefixTape a u t h i) (selector a u h i) u
  stopped : ¬Enters (prefixTape a u t h count) (selector a u h count) u
  tape : e.tape = fun q => prefixTape a u t h count q +
    repeatedWrites (profile b).writes (selector a u h count) (returnSpacing b u) count q
  head : e.head = selector a u h count + (count : Int) * returnSpacing b u + u

theorem trace {a b : Body} (ha : Linear a) (hb : Linear b) (u : Nat) {steps : Nat}
    {t : Tape} {h : Int} {e : Config}
    (hr : StepN [body a u b] steps ⟨t, h, body a u b⟩ e) (he : e.pending = []) :
    ∃ count, Trace a b u t h count e := by
  induction steps using Nat.strongRecOn generalizing t h e with
  | ind steps ih =>
    let updated := applyWrites (profile a).writes t h
    let key := h + (profile a).shift
    have hprefix := (runLinear ha [body a u b] t h).frame (.dynCall u :: b)
    simp only [List.nil_append] at hprefix
    obtain ⟨m, hm, hcall⟩ := UpperEven.afterPrefix hprefix hr he
    change StepN [body a u b] m ⟨updated, key, .dynCall u :: b⟩ e at hcall
    by_cases htest : Enters updated key u
    · have hstep := UpperCounter.call (body := body a u b) (rest := b) htest.1 htest.2
      obtain ⟨l, hl, hentered⟩ := UpperEven.afterPrefix (.single hstep) hcall he
      obtain ⟨k, s, v, j, hs, hrecursive, hrest⟩ := UpperMulti.split_halt hentered he
      have htarget : key + (u : Int) = h + descent a u := by simp [key, descent, Int.add_assoc]
      rw [htarget] at hrecursive
      obtain ⟨count, child⟩ := ih k (by omega) hrecursive rfl
      have hreturn : StepN [body a u b] 1 ⟨v, j, .schedMove u :: b⟩ ⟨v, j - u, b⟩ := .single rfl
      obtain ⟨s', _, hsuffix⟩ := UpperEven.afterPrefix hreturn hrest he
      obtain ⟨_, rfl⟩ := StepN.halted_unique_steps hsuffix he
        (runLinear hb [body a u b] v (j - u)) rfl
      have hresume : j - u = selector a u h (count + 1) + (count : Int) * returnSpacing b u := by
        rw [selector_succ]
        have hchild := child.head
        change j = selector a u (h + descent a u) count + (count : Int) * returnSpacing b u + u at hchild
        omega
      refine ⟨count + 1, ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
      · intro i hi hic
        by_cases hi1 : i = 1
        · subst i
          simpa only [prefixTape_one, selector_one] using htest
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
          rw [prefixTape_succ, selector_succ]
          exact child.entered n (by omega) (by omega)
      · rw [prefixTape_succ, selector_succ]
        exact child.stopped
      · funext q
        change v q + writeValue (profile b).writes (q - (j - u)) = _
        have ht := congrFun child.tape q
        change v q = _ at ht
        rw [hresume, ht, repeatedWrites_snoc, prefixTape_succ, selector_succ]
        dsimp only [updated]
        omega
      · change j - u + (profile b).shift = _
        rw [hresume, Int.natCast_succ, Int.add_mul, Int.one_mul]
        simp only [returnSpacing]
        omega
    · have hskipped : updated (key + (u : Int)) = 0 ∨ updated key ≠ 0 := by
        by_cases hk : updated key = 0
        · by_cases hg : updated (key + (u : Int)) = 0
          · exact Or.inl hg
          · exact (htest ⟨hk, hg⟩).elim
        · exact Or.inr hk
      have hskip := UpperCounter.skipCall (body := body a u b) b hskipped
      obtain ⟨l, _, hsuffix⟩ := UpperEven.afterPrefix hskip hcall he
      obtain ⟨_, rfl⟩ := StepN.halted_unique_steps hsuffix he (runLinear hb [body a u b] updated key) rfl
      refine ⟨1, ⟨by decide, fun i hi hic => by omega, ?_, ?_, ?_⟩⟩
      · simpa only [prefixTape_one, selector_one] using htest
      · funext q
        simp [applyWrites, prefixTape_one, selector_one, repeatedWrites, updated, key]
      · simp [selector_one, returnSpacing, key]
        omega

end Promo.UpperSingleCall
