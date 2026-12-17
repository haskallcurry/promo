import Promo.UpperMulti
import Promo.SmallUpper

namespace Promo.UpperMulti

open SmallUpper (NoHalt noHalt_of_invariant)

private def walkBody : Body := [.move 1, .dynCall 1, .move (-1)]

private def stripe (left : Int) : Tape :=
  fun a => if left ≤ a ∧ a < 0 then 1 else 0

private theorem stripe_add {left : Int} (hl : left ≤ 0) :
    (stripe left).add (left - 1) 1 = stripe (left - 1) := by
  funext a
  by_cases ha : a = left - 1
  · subst a
    simp [stripe, show ¬left ≤ left - 1 by omega, show left - 1 < 0 by omega]
  · rw [Tape.add_other _ ha]
    have he : left ≤ a ↔ left - 1 ≤ a := by omega
    simp only [stripe, he]

private theorem walkReturn (main : Body) (left : Int) (n : Nat) :
    ∀ h, left ≤ h → 0 ≤ h + (n : Int) →
      Steps [main, walkBody] ⟨stripe left, h, walkBody⟩ ⟨stripe left, h, []⟩ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h hl hn
    let t := stripe left
    let procs := [main, walkBody]
    have hmove := Steps.move_step (procs := procs) t h 1 [.dynCall 1, .move (-1)]
    have hret : Steps procs ⟨t, h + 1, [.move (-1)]⟩ ⟨t, h, []⟩ := by
      simpa only [show h + 1 + (-1) = h by omega] using Steps.move_step (procs := procs) t (h + 1) (-1) []
    have hsched : Steps procs ⟨t, h + 1 + (1 : Int), [.schedMove 1, .move (-1)]⟩
        ⟨t, h + 1, [.move (-1)]⟩ := by
      simpa only [show h + 1 + (1 : Int) - (1 : Nat) = h + 1 by omega] using
        Steps.schedMove_step (procs := procs) t (h + 1 + (1 : Int)) 1 [.move (-1)]
    by_cases hz : 0 ≤ h + 1 + (1 : Int)
    · have hskip := Steps.dynCall_skip_zero (procs := procs) t (h + 1) 1 [.move (-1)]
        (by simp [t, stripe, show ¬h + 1 + (1 : Int) < 0 by omega])
      exact hmove.trans (hskip.trans (hsched.trans hret))
    · have hselector : t (h + 1) = 1 := by
        simp [t, stripe, show left ≤ h + 1 by omega, show h + 1 < 0 by omega]
      have hguard : t (h + 1 + (1 : Int)) ≠ 0 := by
        simp [t, stripe, show left ≤ h + 1 + (1 : Int) by omega, show h + 1 + (1 : Int) < 0 by omega]
      have henter := Steps.dynCall_enter (procs := procs) t (h + 1) 1 1 walkBody [.move (-1)]
        hselector hguard rfl
      have hinner := (ih (n - 2) (by omega) (h + 1 + (1 : Int)) (by omega) (by omega)).frame_nil
        [.schedMove 1, .move (-1)]
      exact hmove.trans (henter.trans (hinner.trans (hsched.trans hret)))

private def walkCall (dynamic : Bool) : Instr :=
  if dynamic then .dynCall 1 else .staticCall 1

private theorem walkCallReturn (main : Body) (dynamic : Bool) {left h : Int} (hl : left ≤ h) :
    Steps [main, walkBody] ⟨stripe left, h, [walkCall dynamic]⟩ ⟨stripe left, h, []⟩ := by
  let t := stripe left
  let procs := [main, walkBody]
  have hinner (head : Int) (hle : left ≤ head) : Steps procs ⟨t, head, walkBody⟩ ⟨t, head, []⟩ :=
    walkReturn main left (-head).toNat head hle (by omega)
  cases dynamic with
  | false =>
    by_cases hz : t h = 0
    · exact Steps.staticCall_skip_zero t h 1 [] hz
    · have he : Steps procs ⟨t, h, [.staticCall 1]⟩ ⟨t, h, walkBody⟩ := by
        simpa only [List.append_nil] using Steps.staticCall_enter (procs := procs) t h 1 walkBody [] hz rfl
      exact he.trans (hinner h hl)
  | true =>
    have hret : Steps procs ⟨t, h + (1 : Int), [.schedMove 1]⟩ ⟨t, h, []⟩ := by
      simpa only [show h + (1 : Int) - (1 : Nat) = h by omega] using
        Steps.schedMove_step (procs := procs) t (h + (1 : Int)) 1 []
    by_cases hz : 0 ≤ h + (1 : Int)
    · have hskip := Steps.dynCall_skip_zero (procs := procs) t h 1 []
        (by simp [t, stripe, show ¬h + (1 : Int) < 0 by omega])
      exact hskip.trans hret
    · have hselector : t h = 1 := by simp [t, stripe, hl, show h < 0 by omega]
      have hguard : t (h + (1 : Int)) ≠ 0 := by
        simp [t, stripe, show left ≤ h + (1 : Int) by omega, show h + (1 : Int) < 0 by omega]
      have he := Steps.dynCall_enter (procs := procs) t h 1 1 walkBody [] hselector hguard rfl
      exact he.trans (((hinner (h + (1 : Int)) (by omega)).frame_nil [.schedMove 1]).trans hret)

private def walkMain (callFirst dynamic : Bool) : Body :=
  if callFirst then [walkCall dynamic, .move (-1), .add 1, .move (-1), .dynCall 1]
  else [.move (-1), .add 1, walkCall dynamic, .move (-1), .dynCall 1]

private theorem noHalt_walk (callFirst dynamic : Bool) :
    NoHalt [walkMain callFirst dynamic, walkBody] ⟨Tape.zero, 0, walkMain callFirst dynamic⟩ := by
  let main := walkMain callFirst dynamic
  let procs := [main, walkBody]
  let I (c : Config) : Prop := c.head ≤ 0 ∧ c.tape = stripe c.head ∧ ∃ rest, c.pending = main ++ rest
  refine @noHalt_of_invariant procs I ?_ _ ⟨by change (0 : Int) ≤ 0; decide, ?_, [], List.append_nil _ |>.symm⟩
  · rintro ⟨t, h, pending⟩ ⟨hh, ht, rest, hp⟩
    change t = stripe h at ht
    change pending = main ++ rest at hp
    change h ≤ 0 at hh
    subst t pending
    let pulse : Body := [.move (-1), .add 1]
    let tail := .move (-1) :: .dynCall 1 :: rest
    let h' := h - 1
    have hpulse : Steps procs ⟨stripe h, h, pulse⟩ ⟨stripe h', h', []⟩ := by
      have hm : Steps procs ⟨stripe h, h, pulse⟩ ⟨stripe h, h', [.add 1]⟩ := by
        simpa [h', pulse, Int.sub_eq_add_neg] using Steps.move_step (procs := procs) (stripe h) h (-1) [.add 1]
      exact hm.trans (stripe_add hh ▸ Steps.add_step (procs := procs) (stripe h) h' 1 [])
    have hprep : Steps procs ⟨stripe h, h, main ++ rest⟩ ⟨stripe h', h', tail⟩ := by
      cases callFirst with
      | false =>
        exact (hpulse.frame_nil (walkCall dynamic :: tail)).trans
          ((walkCallReturn main dynamic (left := h') (h := h') (by omega)).frame_nil tail)
      | true =>
        exact ((walkCallReturn main dynamic (left := h) (h := h) (by omega)).frame_nil (pulse ++ tail)).trans
          (hpulse.frame_nil tail)
    have hnextH : h' + (-1) + (1 : Int) = h' := by omega
    have hsel : stripe h' (h' + (-1)) = 0 := by simp [stripe, show ¬h' ≤ h' + (-1) by omega]
    have hguard : stripe h' h' ≠ 0 := by
      simp [stripe, show h' < 0 by omega]
    have hnext : StepN procs 2 ⟨stripe h', h', tail⟩ ⟨stripe h', h', main ++ .schedMove 1 :: rest⟩ := by
      refine .tail (c2 := ⟨stripe h', h' + (-1), .dynCall 1 :: rest⟩) rfl (.single ?_)
      simp [step, hsel, hguard, hnextH, procs, getProc?]
    obtain ⟨n, hn⟩ := hprep
    exact ⟨n + 1, _, hn.trans hnext, by change h' ≤ 0; omega, rfl, _, rfl⟩
  · funext a
    simp [Tape.zero, stripe, show ¬(0 ≤ a ∧ a < 0) by omega]

/-- Recognize leftward entry procedures that fill a contiguous stripe of ones.
The second procedure's dynamic calls travel right within the stripe. -/
def checkMultiplierWalk : List Body → Bool
  | [main, body] => decide (body = walkBody) && [false, true].any fun callFirst =>
    [false, true].any fun dynamic => decide (main = walkMain callFirst dynamic)
  | _ => false

theorem checkMultiplierWalk_sound {procs : List Body} {out : Int}
    (h : checkMultiplierWalk procs = true) (hh : ZeroHaltsWith procs out) : False := by
  fun_cases checkMultiplierWalk procs
  · rename_i main body
    simp only [checkMultiplierWalk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, callFirst, _, dynamic, _, rfl⟩ := h
    obtain ⟨c, ⟨n, hn⟩, hp, _⟩ := hh
    exact noHalt_walk callFirst dynamic hn hp
  · simp [checkMultiplierWalk] at h

end Promo.UpperMulti
