import Promo.SmallUpperStationary
import Promo.UpperSearch.Cancellation
import Promo.UpperSearch.WordSign
import Promo.SmallUpper
import Promo.Shortcuts
import Promo.UpperMultiTree

namespace Promo.UpperSearch

open SmallUpper (TapeLog State)

private theorem cancel_sound {a b : Atom} (h : b.cancel (some a) = true) :
    Cancels a.instr b.instr := by
  cases a <;> cases b <;> simp [Atom.cancel] at h
  all_goals first | exact .adds 1 | exact .adds (-1) | exact .moves 1 | exact .moves (-1)

private theorem allAdjacent_suffix {rel : α → α → Prop} {pre rest : List α}
    (h : allAdjacent rel (pre ++ rest)) : allAdjacent rel rest := by
  induction pre with
  | nil => exact h
  | cons _ pre ih => exact ih h.2

private theorem reduced_next {rev rest : Word} {i : Atom}
    (h : Word.reduced (rev.reverse ++ i :: rest)) : i.cancel rev.head? = false := by
  cases rev with
  | nil => cases i <;> rfl
  | cons p rev =>
    unfold Word.reduced at h
    rw [List.reverse_cons, List.append_assoc] at h
    have hs := allAdjacent_suffix h
    exact hs.1 i rfl

private theorem reducible_of_not_reduced {w : Word} (h : ¬w.reduced) :
    ∃ (pre : Word) (a b : Atom) (suf : Word), w = pre ++ a :: b :: suf ∧
      b.cancel (some a) = true := by
  induction w with
  | nil => exact (h trivial).elim
  | cons a rest ih =>
    cases rest with
    | nil => exact (h ⟨by simp, trivial⟩).elim
    | cons b tail =>
      by_cases hc : b.cancel (some a) = true
      · exact ⟨[], a, b, tail, rfl, hc⟩
      · have ht : ¬Word.reduced (b :: tail) := by
          intro ht
          apply h
          refine ⟨?_, ht⟩
          intro x hx
          cases hx
          exact Bool.eq_false_iff.mpr hc
        obtain ⟨p, x, y, s, hp, hb⟩ := ih ht
        exact ⟨a :: p, x, y, s, by simp only [List.cons_append, ← hp], hb⟩

theorem Atom.sourceCost (i : Atom) : i.instr.sourceCost = i.cost := by
  cases i <;> rfl

theorem Word.cost_le_costFrom (w : Word) (prev : Option Atom) :
    w.cost ≤ w.costFrom prev := by
  induction w generalizing prev with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    simp only [Word.costFrom, Word.cost, List.map_cons, List.sum_cons]
    have h := ih (some i)
    unfold Word.cost at h
    omega

private theorem gap_at_most_two (prev : Option Atom) (i : Atom) : Atom.gap prev i ≤ 2 := by
  cases prev with
  | none => exact Nat.zero_le _
  | some p => cases p <;> cases i <;> simp [Atom.gap]

private theorem costFrom_change_prev (w : Word) (p q : Option Atom) :
    w.costFrom p ≤ w.costFrom q + 2 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons a rest =>
    simp only [Word.costFrom]
    have hg := gap_at_most_two p a
    omega

private theorem costFrom_delete_pair (prev : Option Atom) (pre : Word) (a b : Atom) (suf : Word) :
    Word.costFrom prev (pre ++ suf) ≤ Word.costFrom prev (pre ++ a :: b :: suf) := by
  induction pre generalizing prev with
  | nil =>
    simp only [List.nil_append, Word.costFrom]
    have ha : 0 < a.cost := by cases a <;> simp [Atom.cost]
    have hb : 0 < b.cost := by cases b <;> simp [Atom.cost]
    have hs := costFrom_change_prev suf prev (some b)
    omega
  | cons i pre ih =>
    simp only [List.cons_append, Word.costFrom]
    exact Nat.add_le_add_left (ih (some i)) _

private theorem exists_reduced (w : Word) {z : Int} (h : HaltsBlank w.body z) :
    ∃ u : Word, u.reduced ∧ u.costFrom none ≤ w.costFrom none ∧ HaltsBlank u.body z := by
  by_cases hn : w.reduced
  · exact ⟨w, hn, Nat.le_refl _, h⟩
  · obtain ⟨pre, a, b, suf, hw, hab⟩ := reducible_of_not_reduced hn
    let less := pre ++ suf
    have hs : less.length < w.length := by simp [less, hw]; omega
    have hc : less.costFrom none ≤ w.costFrom none := by
      rw [hw]
      exact costFrom_delete_pair none pre a b suf
    have hr : CancelsTo w.body less.body := by
      simp only [hw, less, Word.body, List.map_append, List.map_cons]
      exact (CancelsTo.refl _).append (.drop (cancel_sound hab) (CancelsTo.refl _))
    have hrun := hr.haltsBlank h
    obtain ⟨u, hred, hlen, hu⟩ := exists_reduced less hrun
    exact ⟨u, hred, Nat.le_trans hlen hc, hu⟩
termination_by w.length

private theorem gap_zero_of_adjacent {p i : Atom}
    (h : Instr.callAdjacent p.instr i.instr) : Atom.gap (some p) i = 0 := by
  cases p <;> cases i <;> simp [Instr.callAdjacent, Atom.instr, Atom.gap] at *

private def PreviousOK (prev : Option Atom) (body : Body) : Prop :=
  ∀ p, prev = some p → ∀ i, body.head? = some i → p.instr.callAdjacent i

private theorem erased_cost_aux {body : Body} {w : Word} {prev : Option Atom}
    (hw : w.body = eraseUnavailableCalls body)
    (hadj : allAdjacent Instr.callAdjacent body) (hprev : PreviousOK prev body) :
    w.costFrom prev ≤ bodySourceCost body := by
  induction body generalizing w prev with
  | nil =>
    cases w <;> simp [Word.body, eraseUnavailableCalls] at hw
    exact Nat.le_refl _
  | cons i rest ih =>
    have htail : allAdjacent Instr.callAdjacent rest := hadj.2
    by_cases hstatic : ∃ k, i = .staticCall (k + 1)
    · obtain ⟨k, rfl⟩ := hstatic
      rw [eraseUnavailableCalls_cons_static] at hw
      have hnext : PreviousOK prev rest := by
        intro p _ j hj
        have hj' := hadj.1 j hj
        cases p <;> cases j <;> simp [Instr.callAdjacent, Atom.instr] at *
      have h := ih hw htail hnext
      simp only [bodySourceCost, List.map_cons, List.sum_cons, Instr.sourceCost] at *
      omega
    · rw [eraseUnavailableCalls_cons_other rest (by simpa using hstatic)] at hw
      cases w with
      | nil => simp [Word.body] at hw
      | cons a rem =>
        simp only [Word.body, List.map_cons, List.cons.injEq] at hw
        obtain ⟨ha, hr⟩ := hw
        have hnext : PreviousOK (some a) rest := by
          intro p he j hj
          cases he
          rw [ha]
          exact hadj.1 j hj
        have hgap : Atom.gap prev a = 0 := by
          cases prev with
          | none => cases a <;> rfl
          | some p =>
            apply gap_zero_of_adjacent
            rw [ha]
            exact hprev p rfl i rfl
        have hb := ih (w := rem) hr htail hnext
        have hc := a.sourceCost
        rw [ha] at hc
        simp only [bodySourceCost, List.map_cons, List.sum_cons, Word.costFrom, hgap] at *
        omega

theorem erased_word_cost {body : Body} {w : Word}
    (hw : w.body = eraseUnavailableCalls body)
    (hadj : allAdjacent Instr.callAdjacent body) :
    w.costFrom none ≤ bodySourceCost body :=
  erased_cost_aux hw hadj (by simp [PreviousOK])

theorem exists_word_of_form {body : Body}
    (hform : ∀ i ∈ body, i.sourceForm ∧ ∀ k, i ≠ .staticCall k) :
    ∃ w : Word, w.body = body := by
  induction body with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    obtain ⟨w, hw⟩ := ih (fun j hj => hform j (List.mem_cons_of_mem _ hj))
    have ⟨h, hn⟩ := hform i (List.mem_cons_self ..)
    have hi : ∃ a : Atom, a.instr = i := by
      cases i with
      | add d =>
        rcases h with rfl | rfl
        · exact ⟨.plus, rfl⟩
        · exact ⟨.minus, rfl⟩
      | move d =>
        rcases h with rfl | rfl
        · exact ⟨.right, rfl⟩
        · exact ⟨.left, rfl⟩
      | staticCall k => exact (hn k rfl).elim
      | dynCall k =>
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
        exact ⟨.dynCall n, rfl⟩
      | schedMove _ => exact h.elim
    obtain ⟨a, ha⟩ := hi
    exact ⟨a :: w, by simp only [Word.body, List.map_cons, ha, ← hw]⟩

private structure Flat where
  writes : TapeLog
  head : Int

private def Flat.config (c : Flat) (pending : Body) : Config :=
  ⟨c.writes.read, c.head, pending⟩

private def Flat.start : Flat := ⟨[], 0⟩

/-- Follow instructions until the first dynamic call that enters procedure 0. -/
private def Flat.advance (c : Flat) : Atom → Option Flat
  | .plus => some { c with writes := (c.head, 1) :: c.writes }
  | .minus => some { c with writes := (c.head, -1) :: c.writes }
  | .left => some { c with head := c.head - 1 }
  | .right => some { c with head := c.head + 1 }
  | .dynCall k =>
    if c.writes.read c.head = 0 ∧ c.writes.read (c.head + (k + 1 : Nat)) ≠ 0 then
      none
    else some c

private theorem flat_advance_steps {c d : Flat} {i : Atom} (h : c.advance i = some d)
    (body rest : Body) :
    Steps [body] (c.config (i.instr :: rest)) (d.config rest) := by
  cases i with
  | plus =>
    cases h
    exact Steps.single rfl
  | minus =>
    cases h
    exact Steps.single rfl
  | left =>
    cases h
    exact Steps.single (by simp [Flat.config, Atom.instr, step, Int.sub_eq_add_neg])
  | right =>
    cases h
    exact Steps.single rfl
  | dynCall k =>
    simp only [Flat.advance] at h
    split at h
    · contradiction
    · rename_i hskip
      cases h
      simp only [Flat.config, Atom.instr]
      apply Steps.trans (c2 := ⟨c.writes.read, c.head + (k + 1 : Nat), .schedMove (k + 1) :: rest⟩)
      · apply Steps.single
        by_cases ht : c.writes.read (c.head + (k + 1 : Nat)) = 0
        · simp [step, Int.natCast_add] at ht ⊢
          simp [ht]
        · have hs : c.writes.read c.head ≠ 0 := by
            intro hz
            exact hskip ⟨hz, ht⟩
          by_cases hnonneg : 0 ≤ c.writes.read c.head
          · have he : getProc? [body] (c.writes.read c.head).toNat = none := by
              obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (c.writes.read c.head).toNat ≠ 0)
              simp [getProc?, hn]
            simp only [Int.natCast_add, Int.natCast_one] at ht
            simp [step, ht, hnonneg, he]
          · simp only [Int.natCast_add, Int.natCast_one] at ht
            simp [step, ht, hnonneg]
      · exact Steps.single (by simp [step])

private def Flat.exec (c : Flat) : Word → Option Flat
  | [] => some c
  | i :: rest => (c.advance i).bind fun d => d.exec rest

private theorem flat_exec_append (c : Flat) (w v : Word) :
    c.exec (w ++ v) = (c.exec w).bind (fun d => d.exec v) := by
  induction w generalizing c with
  | nil => rfl
  | cons i w ih =>
    simp [Flat.exec, ih, Option.bind_assoc]

private theorem flat_exec_steps {c d : Flat} {w : Word} (h : c.exec w = some d) (body : Body) :
    Steps [body] (c.config w.body) (d.config []) := by
  induction w generalizing c with
  | nil =>
    cases h
    exact Steps.refl _ _
  | cons i rest ih =>
    obtain ⟨mid, hs, hrest⟩ := Option.bind_eq_some_iff.mp h
    exact (flat_advance_steps hs body (Word.body rest)).trans (ih hrest)

private theorem flat_advance_bound {c d : Flat} {i : Atom} (h : c.advance i = some d)
    {n : Int} (hn : ∀ addr, -n ≤ c.writes.read addr ∧ c.writes.read addr ≤ n) (addr : Int) :
    -(n + (i.cost : Int)) ≤ d.writes.read addr ∧ d.writes.read addr ≤ n + (i.cost : Int) := by
  cases i with
  | plus | minus =>
    cases h
    have haddr := hn addr
    simp only [TapeLog.read, Atom.cost]
    split <;> omega
  | left | right =>
    cases h
    have haddr := hn addr
    simp only [Atom.cost]
    omega
  | dynCall k =>
    simp only [Flat.advance] at h
    split at h
    · contradiction
    · cases h
      have haddr := hn addr
      simp only [Atom.cost]
      omega

private theorem flat_exec_bound {c d : Flat} {w : Word} (h : c.exec w = some d)
    {n : Int} (hn : ∀ addr, -n ≤ c.writes.read addr ∧ c.writes.read addr ≤ n) (addr : Int) :
    -(n + (w.cost : Int)) ≤ d.writes.read addr ∧ d.writes.read addr ≤ n + (w.cost : Int) := by
  induction w generalizing c n with
  | nil =>
    cases h
    simpa [Word.cost] using hn addr
  | cons i rest ih =>
    obtain ⟨mid, hs, hrest⟩ := Option.bind_eq_some_iff.mp h
    have hb := ih hrest (flat_advance_bound hs hn)
    simpa [Word.cost, Int.add_assoc] using hb

private theorem flat_output_bound {w : Word} {d : Flat} {z : Int}
    (hf : Flat.start.exec w = some d) (hh : HaltsBlank w.body z) :
    -(w.cost : Int) ≤ z ∧ z ≤ (w.cost : Int) := by
  obtain ⟨e, ⟨n, hr⟩, hp, ho⟩ := hh
  obtain ⟨m, hm⟩ := flat_exec_steps hf w.body
  obtain ⟨_, he⟩ := StepN.halted_unique_steps hm rfl hr hp
  subst e
  rw [← ho]
  simpa [Flat.config] using
    flat_exec_bound hf (n := 0) (by intro a; simp [Flat.start, TapeLog.read]) d.head

private theorem flat_call_never_enters (c : Flat) {k : Nat}
    (h : c.writes.read (c.head + (k + 1 : Nat)) = 0) :
    c.advance (.dynCall k) = some c := by
  simp [Flat.advance, h, Int.natCast_add] at h ⊢

private theorem cost_cons_pos (i : Atom) (rest : Word) : 0 < Word.cost (i :: rest) := by
  have hi : 0 < i.cost := by cases i <;> simp [Atom.cost]
  simp only [Word.cost, List.map_cons, List.sum_cons]
  omega

private theorem flat_short (c : Flat) (w : Word) (hw : w.cost ≤ 2)
    (h₀ : c.writes.read c.head = 0)
    (h₁ : c.writes.read (c.head + 1) = 0)
    (h₂ : c.writes.read (c.head + 2) = 0) :
    ∃ d, c.exec w = some d := by
  cases w with
  | nil => exact ⟨c, rfl⟩
  | cons i rest =>
    cases rest with
    | nil =>
      cases i with
      | dynCall k =>
        have hk : k + 1 ≤ 2 := by simpa [Word.cost, Atom.cost] using hw
        have hmenu : k = 0 ∨ k = 1 := by omega
        rcases hmenu with rfl | rfl
        · exact ⟨c, by simp only [Flat.exec, flat_call_never_enters c h₁, Option.bind]⟩
        · exact ⟨c, by simp only [Flat.exec, flat_call_never_enters c h₂, Option.bind]⟩
      | _ => exact ⟨_, rfl⟩
    | cons j tail =>
      have hcost : i.cost + j.cost + Word.cost tail ≤ 2 := by
        simpa [Word.cost, Nat.add_assoc] using hw
      have hi : 0 < i.cost := by cases i <;> simp [Atom.cost]
      have hj : 0 < j.cost := by cases j <;> simp [Atom.cost]
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons z zs =>
          have h := cost_cons_pos z zs
          omega
      subst tail
      have hcall (d : Flat) (hd : c.advance i = some d) (hu : d.writes.read (d.head + 1) = 0) :
          ∃ e, c.exec (i :: j :: []) = some e := by
        cases j with
        | dynCall k =>
          have hk : k + 1 = (Atom.dynCall k).cost := rfl
          have hz : k = 0 := by omega
          subst k
          exact ⟨d, by simp only [Flat.exec, hd, flat_call_never_enters d hu, Option.bind]⟩
        | _ =>
          rw [Flat.exec, hd]
          exact ⟨_, rfl⟩
      cases i with
      | plus =>
        apply hcall _ rfl
        simpa [TapeLog.read, show c.head + 1 ≠ c.head by omega] using h₁
      | minus =>
        apply hcall _ rfl
        simpa [TapeLog.read, show c.head + 1 ≠ c.head by omega] using h₁
      | left =>
        apply hcall _ rfl
        change c.writes.read (c.head - 1 + 1) = 0
        simpa [Int.sub_add_cancel] using h₀
      | right =>
        apply hcall _ rfl
        change c.writes.read (c.head + 1 + 1) = 0
        simpa [Int.add_assoc] using h₂
      | dynCall k =>
        have hk : k + 1 = (Atom.dynCall k).cost := rfl
        have hz : k = 0 := by omega
        subst k
        exact hcall _ (flat_call_never_enters c h₁) h₁

private def flatEnds (budget : Nat) : Option Flat → Bool
  | none => false
  | some c =>
    match budget with
    | 0 => true
    | 1 => (c.advance (.dynCall 0)).isSome
    | 2 => decide (c.writes.read c.head = 0 ∧ c.writes.read (c.head + 1) = 0 ∧
        c.writes.read (c.head + 2) = 0)
    | _ => false

private theorem flatEnds_sound {budget : Nat} {flat : Option Flat}
    (h : flatEnds budget flat = true) {w : Word} (hw : w.cost ≤ budget) :
    ∃ d, flat.bind (·.exec w) = some d := by
  cases flat with
  | none => simp [flatEnds] at h
  | some c =>
    change ∃ d, c.exec w = some d
    rcases budget with _ | _ | _ | n
    · cases w with
      | nil => exact ⟨c, rfl⟩
      | cons i rest =>
        have hc := cost_cons_pos i rest
        omega
    · cases w with
      | nil => exact ⟨c, rfl⟩
      | cons i rest =>
        have hsize : i.cost + Word.cost rest ≤ 1 := by simpa [Word.cost] using hw
        have hi : 0 < i.cost := by cases i <;> simp [Atom.cost]
        cases rest with
        | cons j rest =>
          have hj := cost_cons_pos j rest
          omega
        | nil =>
          cases i with
          | dynCall k =>
            have hk : k = 0 := by simp [Atom.cost] at hsize; omega
            subst k
            obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
            exact ⟨d, by simp only [Flat.exec, hd, Option.bind]⟩
          | _ => exact ⟨_, rfl⟩
    · obtain ⟨h₀, h₁, h₂⟩ := of_decide_eq_true h
      exact flat_short c w hw h₀ h₁ h₂
    · simp [flatEnds] at h

private def choices (n : Nat) : List Atom :=
  [.plus, .minus, .left, .right] ++ (List.range n).map Atom.dynCall

private theorem mem_choices_of_cost_le {i : Atom} {n : Nat} (h : i.cost ≤ n) :
    i ∈ choices n := by
  cases i with
  | dynCall k =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by simp [Atom.cost] at h; omega), rfl⟩
  | _ => simp [choices]

/-- The selected upper bound, with a matching lower bound when using sign symmetry. -/
def OutputBound (both : Bool) (bound output : Int) : Prop :=
  output ≤ bound ∧ (both = true → -output ≤ bound)

instance (both : Bool) (bound output : Int) : Decidable (OutputBound both bound output) := by
  unfold OutputBound
  infer_instance

private theorem OutputBound.weaken {both : Bool} {b b' z : Int}
    (h : OutputBound both b z) (hle : b ≤ b') : OutputBound both b' z :=
  ⟨Int.le_trans h.1 hle, fun hboth => Int.le_trans (h.2 hboth) hle⟩

private theorem flat_word_bound {both : Bool} {w : Word} {d : Flat} {z bound : Int}
    (hf : Flat.start.exec w = some d) (hh : HaltsBlank w.body z)
    (hlen : (w.cost : Int) ≤ bound) : OutputBound both bound z := by
  obtain ⟨hl, hu⟩ := flat_output_bound hf hh
  exact ⟨Int.le_trans hu hlen, fun _ => by omega⟩

/-- An optional sound filter for cases that admit a direct output bound. -/
structure BodyCheck where
  accepts : Bool → Int → Body → Bool
  sound : ∀ {both bound body output}, accepts both bound body = true →
    (body.length : Int) ≤ bound → HaltsBlank body output → OutputBound both bound output

def BodyCheck.none : BodyCheck :=
  ⟨fun _ _ _ => false, fun h => nomatch h⟩

private theorem word_length_le_cost (w : Word) : w.length ≤ w.cost := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    have hi : 0 < i.cost := by cases i <;> simp [Atom.cost]
    simp only [Word.cost, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

private def checkWord (quick : BodyCheck) (both : Bool) (except : List Body) (bound : Int) (rev : Word) (flat : Option Flat) : Bool :=
  match flat with
  | some _ => true
  | none =>
    let body := Word.body rev.reverse
    let c : State := ⟨[], 0, body⟩
    quick.accepts both bound body || match SmallUpper.haltWithin [body] 24 c with
    | some z => decide (OutputBound both bound z)
    | none =>
      SmallUpper.checkDivergesFrom [body] 24 12 c ||
        (except.any fun b => decide (b = body)) ||
        match SmallUpper.haltWithin [body] 52 c with
        | some z => decide (OutputBound both bound z)
        | none =>
          SmallUpper.checkDivergesFrom [body] 48 48 c ||
            match SmallUpper.haltWithin [body] (if bound ≤ 8 then 96 else 256) c with
            | some z => decide (OutputBound both bound z)
            | none => false

private theorem checkWord_sound {quick : BodyCheck} {both : Bool} {except : List Body} {bound z : Int} {rev : Word} {flat : Option Flat}
    (h : checkWord quick both except bound rev flat = true)
    (hexcept : ∀ b ∈ except, SmallUpper.NoHalt [b] ⟨Tape.zero, 0, b⟩)
    (hflat : Flat.start.exec rev.reverse = flat) (hlen : (Word.cost rev.reverse : Int) ≤ bound)
    (hh : HaltsBlank (Word.body rev.reverse) z) : OutputBound both bound z := by
  cases flat with
  | some c => exact flat_word_bound hflat hh hlen
  | none =>
    simp only [checkWord, Bool.or_eq_true] at h
    rcases h with ha | h
    · have hlen' : ((Word.body rev.reverse).length : Int) ≤ bound := by
        exact Int.le_trans (Int.ofNat_le.mpr (by
          simpa [Word.body] using word_length_le_cost rev.reverse)) hlen
      exact quick.sound ha hlen' hh
    obtain ⟨d, ⟨n, hd⟩, hp, hz⟩ := hh
    have hhalt {b : Body} {fuel : Nat} {v : Int}
        (hb : b = Word.body rev.reverse)
        (he : SmallUpper.haltWithin [b] fuel ⟨[], 0, b⟩ = some v)
        (hv : decide (OutputBound both bound v) = true) : OutputBound both bound z := by
      subst b
      obtain ⟨k, e, hs, hpe, hval⟩ := SmallUpper.haltWithin_sound he
      obtain ⟨_, rfl⟩ := StepN.halted_unique_steps hs hpe hd hp
      exact (hz.symm.trans hval) ▸ of_decide_eq_true hv
    split at h
    · exact hhalt rfl (by assumption) h
    · simp only [Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact (SmallUpper.checkDivergesFrom_sound h hd hp).elim
      · obtain ⟨b, hb, he⟩ := List.any_eq_true.mp h
        exact (hexcept _ (of_decide_eq_true he ▸ hb) hd hp).elim
      · split at h
        · exact hhalt rfl (by assumption) h
        · simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · exact (SmallUpper.checkDivergesFrom_sound h hd hp).elim
          · split at h
            · exact hhalt rfl (by assumption) h
            · contradiction

private def cutPrefix (budget : Nat) (rev : Word) (flat next : Option Flat) : Bool :=
  budget != 0 && flat.isSome && next.isNone &&
    (SmallUpper.checkStationaryPrefix (Word.body rev.reverse) ||
      SmallUpper.checkDivergesPrefix (Word.body rev.reverse) 18 10)

private theorem cutPrefix_noHalt {budget : Nat} {flat next : Option Flat} {rev : Word}
    (h : cutPrefix budget rev flat next = true) (rest : Word) :
    let b := Word.body (rev.reverse ++ rest)
    SmallUpper.NoHalt [b] ⟨Tape.zero, 0, b⟩ := by
  have hl : Instr.staticCall 0 ∉ Word.body rev.reverse := by
    intro hm
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    cases i <;> contradiction
  have he : Word.body (rev.reverse ++ rest) = Word.body rev.reverse ++ rest.body := by
    simp [Word.body]
  simp only [cutPrefix, Bool.and_eq_true] at h
  dsimp only
  rw [he]
  intro n d hr
  have hor := h.2
  simp only [Bool.or_eq_true] at hor
  rcases hor with hstationary | hgeneric
  · exact SmallUpper.checkStationaryPrefix_sound hstationary rest.body hr
  · exact SmallUpper.checkDivergesPrefix_sound hgeneric hl rest.body hr

private def checkWords (quick : BodyCheck) (both : Bool) (except : List Body) (bound : Int) : Nat → Nat → Word → Option Flat → Bool
  | 0, _, rev, flat => checkWord quick both except bound rev flat
  | _ + 1, 0, rev, flat => checkWord quick both except bound rev flat
  | fuel + 1, budget + 1, rev, flat =>
    flatEnds (budget + 1) flat || (checkWord quick both except bound rev flat &&
      (choices (budget + 1)).all fun i =>
        let cost := i.cost + Atom.gap rev.head? i
        if cost ≤ budget + 1 ∧ i.cancel rev.head? = false ∧
          (both = true → i.signAllowed rev = true) then
          let next := flat.bind (·.advance i)
          cutPrefix (budget + 1 - cost) (i :: rev) flat next ||
            checkWords quick both except bound fuel (budget + 1 - cost) (i :: rev) next
        else true)

private theorem checkWords_sound {quick : BodyCheck} {both : Bool} {except : List Body} {bound z : Int} {fuel budget : Nat}
    {rev rest : Word} {flat : Option Flat} (h : checkWords quick both except bound fuel budget rev flat = true)
    (hexcept : ∀ b ∈ except, SmallUpper.NoHalt [b] ⟨Tape.zero, 0, b⟩)
    (hflat : Flat.start.exec rev.reverse = flat)
    (hfuel : budget ≤ fuel) (hlen : rest.costFrom rev.head? ≤ budget)
    (hred : Word.reduced (rev.reverse ++ rest))
    (hcanonical : both = true → Word.positiveFirst (rev.reverse ++ rest) = true)
    (hbound : (Word.cost (rev.reverse ++ rest) : Int) ≤ bound)
    (hh : HaltsBlank (Word.body (rev.reverse ++ rest)) z) : OutputBound both bound z := by
  induction rest generalizing rev flat fuel budget with
  | nil =>
    simp only [List.append_nil] at hbound hh
    by_cases hflatEnd : flatEnds budget flat = true
    · obtain ⟨d, hd⟩ := flatEnds_sound hflatEnd (w := []) (Nat.zero_le _)
      have he : Flat.start.exec rev.reverse = some d := by
        simpa [Flat.exec, Option.bind_fun_some, ← hflat] using hd
      exact flat_word_bound he hh hbound
    have hword : checkWord quick both except bound rev flat = true := by
      cases fuel <;> cases budget <;> simp_all [checkWords, Bool.and_eq_true]
    exact checkWord_sound hword hexcept hflat hbound hh
  | cons i rest ih =>
    have hi : 0 < i.cost := by cases i <;> simp [Atom.cost]
    have hsize : i.cost + Atom.gap rev.head? i + Word.costFrom (some i) rest ≤ budget := hlen
    by_cases hflatEnd : flatEnds budget flat = true
    · have hcost := Nat.le_trans ((Word.cost_le_costFrom (i :: rest) rev.head?)) hlen
      obtain ⟨d, hd⟩ := flatEnds_sound hflatEnd hcost
      rw [← hflat, ← flat_exec_append] at hd
      exact flat_word_bound hd hh hbound
    cases budget with
    | zero => omega
    | succ budget =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [checkWords, Bool.or_eq_true, hflatEnd, Bool.false_eq_true, false_or,
          Bool.and_eq_true] at h
        have hcheck := List.all_eq_true.mp h.2 i (mem_choices_of_cost_le (by omega))
        rw [ite_eq_left ⟨by omega, reduced_next hred,
          fun hb => Word.positiveFirst_next (hcanonical hb)⟩] at hcheck
        simp only [Bool.or_eq_true] at hcheck
        rcases hcheck with hcut | hcheck
        · obtain ⟨d, ⟨n, hd⟩, hp, _⟩ := hh
          have hno := cutPrefix_noHalt hcut rest (n := n) (d := d)
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hno
          exact (hno hd hp).elim
        have hflat' : Flat.start.exec (i :: rev).reverse = flat.bind (·.advance i) := by
          rw [List.reverse_cons, flat_exec_append, hflat]
          simp only [Flat.exec]
          have he : ∀ c : Flat, (c.advance i).bind some = c.advance i := by
            intro c
            cases c.advance i <;> rfl
          simp only [he]
        apply ih hcheck hflat' (by omega) (by simp only [List.head?_cons]; omega)
        · simpa [List.reverse_cons, List.append_assoc] using hred
        · simpa [List.reverse_cons, List.append_assoc] using hcanonical
        · simpa [List.reverse_cons, List.append_assoc] using hbound
        · simpa [List.reverse_cons, List.append_assoc] using hh

/-- Check all reduced one-procedure programs of weight at most `budget`. -/
def checkSingleProcedure (budget : Nat) (bound : Int) (except : List Body := [])
    (quick : BodyCheck := .none) (both : Bool := false) : Bool :=
  checkWords quick both except bound budget budget [] (some Flat.start)

open UpperMulti (SearchTree)

private def wordTree (quick : BodyCheck) (both : Bool) (except : List Body) (bound : Int) (rev : Word) : Option Flat → SearchTree
  | none =>
    if quick.accepts both bound (Word.body rev.reverse) then .leaf true
    else .leaf (checkWord quick both except bound rev none)
  | some _ => .leaf true

private def searchTree (quick : BodyCheck) (both : Bool) (except : List Body) (bound : Int) : Nat → Nat → Word → Option Flat → SearchTree
  | 0, _, rev, flat => wordTree quick both except bound rev flat
  | _ + 1, 0, rev, flat => wordTree quick both except bound rev flat
  | fuel + 1, budget + 1, rev, flat =>
    if flatEnds (budget + 1) flat then .leaf true else .branch
      (wordTree quick both except bound rev flat :: (choices (budget + 1)).map fun i =>
        let cost := i.cost + Atom.gap rev.head? i
        if cost ≤ budget + 1 ∧ i.cancel rev.head? = false ∧
          (both = true → i.signAllowed rev = true) then
          let next := flat.bind (·.advance i)
          if cutPrefix (budget + 1 - cost) (i :: rev) flat next then .leaf true else
            searchTree quick both except bound fuel (budget + 1 - cost) (i :: rev) next
        else .leaf true)

private theorem wordTree_passes (quick : BodyCheck) (both : Bool) (except : List Body) (bound : Int) (rev : Word)
    (flat : Option Flat) : (wordTree quick both except bound rev flat).passes = checkWord quick both except bound rev flat := by
  cases flat with
  | some _ => rfl
  | none =>
    by_cases h : quick.accepts both bound (Word.body rev.reverse) = true
    · simp [wordTree, checkWord, h]
    · simp [wordTree, h]

private theorem searchTree_passes (quick : BodyCheck) (both : Bool) (except : List Body) (bound : Int)
    (fuel budget : Nat) (rev : Word) (flat : Option Flat) :
    (searchTree quick both except bound fuel budget rev flat).passes = checkWords quick both except bound fuel budget rev flat := by
  induction fuel generalizing budget rev flat with
  | zero => exact wordTree_passes ..
  | succ fuel ih =>
    cases budget with
    | zero => exact wordTree_passes ..
    | succ budget =>
      cases hp : flatEnds (budget + 1) flat with
      | true => simp [searchTree, checkWords, hp]
      | false =>
        simp only [searchTree, checkWords, hp, Bool.false_eq_true, Bool.false_or, ite_false,
          SearchTree.passes_branch, List.all_cons, wordTree_passes, List.all_map]
        congr 2
        funext i
        simp only [Function.comp_apply]
        by_cases h : i.cost + Atom.gap rev.head? i ≤ budget + 1 ∧ i.cancel rev.head? = false ∧
          (both = true → i.signAllowed rev = true)
        · rw [ite_eq_left h, ite_eq_left h]
          split <;> rename_i hh
          · simp [hh]
          · simp [hh, ih]
        · simp only [h, ite_false, SearchTree.passes_leaf]

/-- Partition the single-procedure search into smaller kernel computations. -/
def singleProcedureTree (budget : Nat) (bound : Int) (except : List Body := [])
    (quick : BodyCheck := .none) (both : Bool := false) : SearchTree :=
  searchTree quick both except bound budget budget [] (some Flat.start)

theorem checkSingleProcedure_of_tree {budget : Nat} {bound : Int} {except : List Body} {quick : BodyCheck} {both : Bool}
    (h : (singleProcedureTree budget bound except quick both).passes = true) :
    checkSingleProcedure budget bound except quick both = true := by
  simpa only [singleProcedureTree, checkSingleProcedure, searchTree_passes] using h

theorem checkSingleProcedure_body_sound {budget : Nat} {bound z : Int} {except : List Body} {quick : BodyCheck} {both : Bool}
    (hc : checkSingleProcedure budget bound except quick both = true)
    (hexcept : ∀ b ∈ except, SmallUpper.NoHalt [b] ⟨Tape.zero, 0, b⟩)
    (hbound : (budget : Int) ≤ bound)
    {body : Body} (hcost : bodySourceCost body ≤ budget)
    (hform : ∀ i ∈ body, i.sourceForm) (hadj : allAdjacent Instr.callAdjacent body)
    (hh : HaltsBlank body z) : z ≤ bound := by
  obtain ⟨word, hw⟩ := exists_word_of_form (erase_sourceForm hform)
  have hwcost : word.costFrom none ≤ budget :=
    Nat.le_trans (erased_word_cost hw hadj) hcost
  have hrun : HaltsBlank word.body z := by
    rw [hw]
    exact haltsBlank_erase hh
  obtain ⟨w, hwred, hwle, hwrun⟩ := exists_reduced word hrun
  have hwcost' := Nat.le_trans hwle hwcost
  have hzbound : (w.cost : Int) ≤ bound :=
    Int.le_trans (Int.ofNat_le.mpr (Nat.le_trans (w.cost_le_costFrom none) hwcost')) hbound
  by_cases hflip : both = true ∧ w.positiveFirst = false
  · have hc' : w.flipSign.costFrom none ≤ budget := by
      have he := Word.costFrom_flipSign w none
      change w.flipSign.costFrom none = w.costFrom none at he
      exact he.symm ▸ hwcost'
    have hrun' : HaltsBlank w.flipSign.body (-z) := by
      rw [Word.body_flipSign]
      exact haltsBlank_flipSign hwrun
    have hp : w.flipSign.positiveFirst = true := Word.positiveFirst_flipSign hflip.2
    have hf : OutputBound both bound (-z) :=
      checkWords_sound hc hexcept rfl (Nat.le_refl _) hc'
        ((Word.reduced_flipSign w).mpr hwred) (fun _ => hp) (by simpa using hzbound) hrun'
    simpa using hf.2 hflip.1
  · have hp (hb : both = true) : w.positiveFirst = true :=
      by cases h : w.positiveFirst <;> simp_all
    exact (checkWords_sound hc hexcept rfl (Nat.le_refl _) hwcost' hwred hp hzbound hwrun).1

theorem checkSingleProcedure_sound {budget : Nat} {bound z : Int} {except : List Body} {quick : BodyCheck} {both : Bool}
    (hc : checkSingleProcedure budget bound except quick both = true)
    (hexcept : ∀ b ∈ except, SmallUpper.NoHalt [b] ⟨Tape.zero, 0, b⟩)
    (hbound : (budget : Int) ≤ bound)
    {source : String} (hlen : progLen source ≤ budget) (hh : HaltsWith source 0 z)
    (hsize : (decode source).procs.length = 1) : z ≤ bound := by
  obtain ⟨body, hp⟩ := List.length_eq_one_iff.mp hsize
  have hcost : bodySourceCost body = progLen source := by
    have he := decodeSymbols_length_cost (filterSymbols source)
    change (decodeSymbols (filterSymbols source)).procs = [body] at hp
    rw [hp] at he
    simpa [progLen] using he
  have hmem : body ∈ (decode source).procs := by simp [hp]
  have hform := decodeSymbols_sourceForm (filterSymbols source) body hmem
  have hadj := decodeSymbols_sourceAdjacent (filterSymbols source) body hmem
  exact checkSingleProcedure_body_sound hc hexcept hbound (hcost ▸ hlen) hform
    (allAdjacent.imp (fun _ _ => Instr.callAdjacent_of_sourceAdjacent) hadj)
    (haltsBlank_of_source hp hh)

end Promo.UpperSearch
