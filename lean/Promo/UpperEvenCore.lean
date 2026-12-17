import Promo.UpperCounter
import Promo.UpperMultiQuiet

namespace Promo.UpperEven

/-- The cells not used for counters serve as zero selectors. -/
def BlankOdd (t : Tape) : Prop := ∀ a, a % 2 = 1 → t a = 0

theorem BlankOdd.add {t : Tape} (ht : BlankOdd t) {h : Int} (hh : h % 2 = 0) (d : Int) :
    BlankOdd (t.add h d) := by
  intro a ha
  rw [Tape.add_other _ (by omega)]
  exact ht a ha

/-- A terminating call either has a zero guard or completes a recursive execution
at the target. The returned head is measured before the scheduled left move. -/
inductive Returned (body : Body) : Nat → Tape → Int → Tape → Int → Prop where
  | skipped {t h} (hz : t h = 0) : Returned body 0 t h t h
  | entered {n t h u j} (hn : t h ≠ 0)
      (hr : StepN [body] n ⟨t, h, body⟩ ⟨u, j, []⟩) : Returned body n t h u j

theorem afterPrefix {procs : List Body} {k n : Nat} {c d e : Config}
    (hp : StepN procs k c d) (hr : StepN procs n c e) (he : e.pending = []) :
    ∃ m, n = k + m ∧ StepN procs m d e := by
  induction hp generalizing n with
  | refl _ => exact ⟨n, by simp, hr⟩
  | tail hstep _ ih =>
    cases hr with
    | refl => simp [StepN.halting_step_none he] at hstep
    | tail hstep' hr =>
      rw [hstep] at hstep'
      cases hstep'
      obtain ⟨m, hm, hs⟩ := ih hr
      exact ⟨m, by omega, hs⟩

theorem splitCall {body rest : Body} {t : Tape} {h : Int} {n : Nat} {e : Config}
    (hk : t (h - 1) = 0)
    (hr : StepN [body] n ⟨t, h - 1, .dynCall 1 :: rest⟩ e) (he : e.pending = []) :
    ∃ k m u j, n = k + m + 2 ∧ Returned body k t h u j ∧
      StepN [body] m ⟨u, j - 1, rest⟩ e := by
  have htarget : h - 1 + (↑(1 : Nat) : Int) = h := by omega
  by_cases hg : t h = 0
  · have hs := UpperCounter.skipCall (body := body) (h := h - 1) (t := t) (n := 1) rest
      (Or.inl (by rwa [htarget]))
    obtain ⟨m, hm, hs⟩ := afterPrefix hs hr he
    exact ⟨0, m, t, h, by omega, .skipped hg, hs⟩
  · have hs := UpperCounter.call (body := body) (h := h - 1) (t := t) (n := 1) (rest := rest)
      hk (by rwa [htarget])
    rw [htarget] at hs
    obtain ⟨l, hl, hs⟩ := afterPrefix (.single hs) hr he
    obtain ⟨k, m, u, j, hm, hb, hs⟩ := UpperMulti.split_halt hs he
    have hret : StepN [body] 1 ⟨u, j, .schedMove 1 :: rest⟩ ⟨u, j - 1, rest⟩ := .single rfl
    obtain ⟨m', hm', hs⟩ := afterPrefix hret hs he
    exact ⟨k, m', u, j, by omega, .entered hg hb, hs⟩

end Promo.UpperEven
