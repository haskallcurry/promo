import Promo.Semantics

namespace Promo.UpperSingleCall

def unitInstr : Instr → Bool
  | .add d | .move d => decide (d = 1 ∨ d = -1)
  | _ => false

def Linear (b : Body) : Prop := b.all unitInstr = true

theorem linear_cons {i : Instr} {b : Body} :
    Linear (i :: b) ↔ unitInstr i = true ∧ Linear b := by
  simp [Linear]

abbrev Write := Int × Int

/-- A call-free fragment's displacement and the offsets of its writes from its entry. -/
structure Profile where
  shift : Int
  moves : Nat
  writes : List Write

def profile : Body → Profile
  | [] => ⟨0, 0, []⟩
  | .add d :: b =>
    let p := profile b
    { p with writes := (0, d) :: p.writes }
  | .move d :: b =>
    let p := profile b
    ⟨d + p.shift, p.moves + 1, p.writes.map fun w => (d + w.1, w.2)⟩
  | _ :: b => profile b

def writeValue : List Write → Int → Int
  | [], _ => 0
  | w :: rest, a => (if a = w.1 then w.2 else 0) + writeValue rest a

private theorem writeValue_shift (ws : List Write) (d a : Int) :
    writeValue (ws.map fun w => (d + w.1, w.2)) a = writeValue ws (a - d) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [List.map_cons, writeValue, writeValue, ih]
    have h : (a = d + w.1) ↔ (a - d = w.1) := by omega
    simp [h]

def applyWrites (ws : List Write) (t : Tape) (h : Int) : Tape :=
  fun a => t a + writeValue ws (a - h)

theorem runLinear {b : Body} (hb : Linear b) (p : List Body) (t : Tape) (h : Int) :
    StepN p b.length ⟨t, h, b⟩
      ⟨applyWrites (profile b).writes t h, h + (profile b).shift, []⟩ := by
  induction b generalizing t h with
  | nil =>
    have ht : applyWrites [] t h = t := by funext a; simp [applyWrites, writeValue]
    simpa [profile, ht] using StepN.refl (procs := p) ⟨t, h, []⟩
  | cons i b ih =>
    obtain ⟨hi, hrest⟩ := linear_cons.mp hb
    cases i with
    | add d =>
      have hwrite : applyWrites (profile b).writes (t.add h d) h =
          applyWrites (profile (.add d :: b)).writes t h := by
        funext a
        by_cases ha : a = h
        · subst a
          simp [applyWrites, writeValue, profile, Int.add_assoc]
        · have hs : a - h ≠ 0 := by omega
          simp [applyWrites, writeValue, profile, hs, ha]
      exact .tail rfl (hwrite ▸ ih hrest (t.add h d) h)
    | move d =>
      have hwrite : applyWrites (profile b).writes t (h + d) =
          applyWrites (profile (.move d :: b)).writes t h := by
        funext a
        simp only [profile, applyWrites, writeValue_shift]
        rw [show a - h - d = a - (h + d) by omega]
      have hs := ih hrest t (h + d)
      rw [hwrite, Int.add_assoc] at hs
      exact .tail rfl hs
    | staticCall _ | dynCall _ | schedMove _ => simp [unitInstr] at hi

structure ProfileBounds (p : Profile) (length : Nat) : Prop where
  cost : p.moves + p.writes.length = length
  displacement : -((p.moves : Int)) ≤ p.shift ∧ p.shift ≤ p.moves
  writeRoute : ∀ w ∈ p.writes, 2 * w.1 - p.shift ≤ p.moves ∧ p.shift - 2 * w.1 ≤ p.moves
  unitWrites : ∀ w ∈ p.writes, -1 ≤ w.2 ∧ w.2 ≤ 1

/-- Visiting a write at `a` on the way from zero to `shift` needs at least
`2 * a - shift` moves and at least `shift - 2 * a` moves. -/
theorem profileBounds {b : Body} (hb : Linear b) : ProfileBounds (profile b) b.length := by
  induction b with
  | nil => exact ⟨rfl, by decide, by simp [profile], by simp [profile]⟩
  | cons i b ih =>
    obtain ⟨hi, hrest⟩ := linear_cons.mp hb
    have hp := ih hrest
    cases i with
    | add d =>
      have hd : d = 1 ∨ d = -1 := by simpa [unitInstr] using hi
      refine ⟨?_, hp.displacement, ?_, ?_⟩
      · simp only [profile, List.length_cons, ← Nat.add_assoc, hp.cost]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · have ⟨hlo, hhi⟩ := hp.displacement
          change 2 * 0 - (profile b).shift ≤ (profile b).moves ∧
            (profile b).shift - 2 * 0 ≤ (profile b).moves
          omega
        · exact hp.writeRoute _ hw
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · change -1 ≤ d ∧ d ≤ 1
          omega
        · exact hp.unitWrites _ hw
    | move d =>
      have hd : d = 1 ∨ d = -1 := by simpa [unitInstr] using hi
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hc := hp.cost
        simp only [profile, List.length_map, List.length_cons]
        omega
      · have ⟨hlo, hhi⟩ := hp.displacement
        change -(((profile b).moves + 1 : Nat) : Int) ≤ d + (profile b).shift ∧
          d + (profile b).shift ≤ (((profile b).moves + 1 : Nat) : Int)
        omega
      · intro w hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
        obtain ⟨hl, hr⟩ := hp.writeRoute a ha
        change 2 * (d + a.1) - (d + (profile b).shift) ≤ (((profile b).moves + 1 : Nat) : Int) ∧
          d + (profile b).shift - 2 * (d + a.1) ≤ (((profile b).moves + 1 : Nat) : Int)
        omega
      · intro w hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
        exact hp.unitWrites a ha
    | staticCall _ | dynCall _ | schedMove _ => simp [unitInstr] at hi

theorem linearCost {b : Body} (hb : Linear b) : bodySourceCost b = b.length := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    obtain ⟨hi, hrest⟩ := linear_cons.mp hb
    cases i with
    | add _ | move _ =>
      have hs := ih hrest
      simp [bodySourceCost, Instr.sourceCost] at hs ⊢
      omega
    | staticCall _ | dynCall _ | schedMove _ => simp [unitInstr] at hi

theorem writeValue_ne_zero_has_write {ws : List Write} {a : Int} (hn : writeValue ws a ≠ 0) :
    ∃ w ∈ ws, w.1 = a := by
  induction ws with
  | nil => simp [writeValue] at hn
  | cons w rest ih =>
    by_cases hw : a = w.1
    · exact ⟨w, by simp, hw.symm⟩
    · obtain ⟨v, hv, he⟩ := ih (by simpa [writeValue, hw] using hn)
      exact ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem writeValue_bound {ws : List Write} (hw : ∀ w ∈ ws, -1 ≤ w.2 ∧ w.2 ≤ 1) (a : Int) :
    -((ws.length : Int)) ≤ writeValue ws a ∧ writeValue ws a ≤ ws.length := by
  induction ws with
  | nil => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | cons w rest ih =>
    have ⟨hl, hr⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    have ⟨hwl, hwu⟩ := hw w (by simp)
    simp only [writeValue, List.length_cons, Int.natCast_succ]
    split <;> omega

/-- Accumulate a fragment's writes over equally spaced starting heads. -/
def repeatedWrites (ws : List Write) (h step : Int) : Nat → Int → Int
  | 0, _ => 0
  | n + 1, a => writeValue ws (a - h) + repeatedWrites ws (h + step) step n a

theorem repeatedWrites_snoc (ws : List Write) (h step : Int) (n : Nat) (a : Int) :
    repeatedWrites ws h step (n + 1) a =
      repeatedWrites ws h step n a + writeValue ws (a - (h + (n : Int) * step)) := by
  induction n generalizing h with
  | zero => simp [repeatedWrites]
  | succ n ih =>
    change writeValue ws (a - h) + repeatedWrites ws (h + step) step (n + 1) a =
      writeValue ws (a - h) + repeatedWrites ws (h + step) step n a +
        writeValue ws (a - (h + (↑(n + 1) : Int) * step))
    rw [ih]
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [show h + step + (n : Int) * step = h + ((n : Int) * step + step) by omega]
    omega

theorem repeatedWrites_translate (ws : List Write) (h step : Int) (n : Nat) (a d : Int) :
    repeatedWrites ws (h + d) step n (a + d) = repeatedWrites ws h step n a := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [repeatedWrites]
    rw [show a + d - (h + d) = a - h by omega,
      show h + d + step = h + step + d by omega, ih]

theorem repeatedWrites_stationary (ws : List Write) (h : Int) (n : Nat) (a : Int) :
    repeatedWrites ws h 0 n a = (n : Int) * writeValue ws (a - h) := by
  induction n with
  | zero => simp [repeatedWrites]
  | succ n ih =>
    simp only [repeatedWrites, Int.add_zero, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem repeatedWrites_bound {ws : List Write} (hw : ∀ w ∈ ws, -1 ≤ w.2 ∧ w.2 ≤ 1)
    (h step : Int) (n : Nat) (a : Int) :
    -((n : Int) * ws.length) ≤ repeatedWrites ws h step n a ∧
      repeatedWrites ws h step n a ≤ (n : Int) * ws.length := by
  induction n generalizing h with
  | zero => simp [repeatedWrites]
  | succ n ih =>
    obtain ⟨hl, hr⟩ := ih (h + step)
    obtain ⟨hvl, hvr⟩ := writeValue_bound hw (a - h)
    simp only [repeatedWrites, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem repeatedWrites_cons (w : Write) (ws : List Write) (h step : Int) (n : Nat) (a : Int) :
    repeatedWrites (w :: ws) h step n a =
      repeatedWrites [w] h step n a + repeatedWrites ws h step n a := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [repeatedWrites, writeValue, Int.add_zero, ih]; omega

private theorem repeatedWrites_once_zero (w : Write) (h step : Int) (n : Nat) (a : Int)
    (hpast : (0 < step ∧ a < h + w.1) ∨ (step < 0 ∧ h + w.1 < a)) :
    repeatedWrites [w] h step n a = 0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hne : a - h ≠ w.1 := by omega
    have hr := ih (h + step) (by omega)
    simp [repeatedWrites, writeValue, hne, hr]

private theorem repeatedWrites_once (w : Write) (hw : -1 ≤ w.2 ∧ w.2 ≤ 1)
    {step : Int} (hs : step ≠ 0) (h : Int) (n : Nat) (a : Int) :
    -1 ≤ repeatedWrites [w] h step n a ∧ repeatedWrites [w] h step n a ≤ 1 := by
  induction n generalizing h with
  | zero => simp [repeatedWrites]
  | succ n ih =>
    by_cases hz : a - h = w.1
    · have hrest := repeatedWrites_once_zero w (h + step) step n a (by omega)
      simpa [repeatedWrites, writeValue, hz, hrest] using hw
    · simpa [repeatedWrites, writeValue, hz] using ih (h + step)

/-- At nonzero spacing every write site affects a given cell at most once. -/
theorem repeatedWrites_bound_distinct {ws : List Write}
    (hw : ∀ w ∈ ws, -1 ≤ w.2 ∧ w.2 ≤ 1) {step : Int} (hs : step ≠ 0)
    (h : Int) (n : Nat) (a : Int) :
    -((ws.length : Int)) ≤ repeatedWrites ws h step n a ∧
      repeatedWrites ws h step n a ≤ ws.length := by
  induction ws with
  | nil =>
    obtain ⟨hl, hr⟩ := repeatedWrites_bound hw h step n a
    simpa using And.intro hl hr
  | cons w rest ih =>
    obtain ⟨hl, hr⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    obtain ⟨hwl, hwu⟩ := repeatedWrites_once w (hw w (by simp)) hs h n a
    rw [repeatedWrites_cons]
    simp only [List.length_cons, Int.natCast_succ]
    omega

end Promo.UpperSingleCall
