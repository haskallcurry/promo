import Promo.Semantics

namespace Promo.SmallUpper

/-! A finite checker that accepts a halting execution within an output bound, or a
    repeatable execution prefix. The latter can grow the stack, alter the tape, or
    move into fresh cells. -/

/-- A finite tape log. Each entry contributes an increment to its address. -/
abbrev TapeLog := List (Int × Int)

def TapeLog.read : TapeLog → Tape
  | [], _ => 0
  | (a, v) :: rest, b => if b = a then TapeLog.read rest b + v else TapeLog.read rest b

structure State where
  writes : TapeLog
  head : Int
  pending : Body

def State.config (c : State) : Config :=
  ⟨c.writes.read, c.head, c.pending⟩

private def callTarget (procs : List Body) (k : Int) : Body :=
  if 0 ≤ k then (getProc? procs k.toNat).getD [] else []

private theorem step_static (procs : List Body) (t : Tape) (h : Int) (k : Nat) (rest : Body) :
    step procs ⟨t, h, .staticCall k :: rest⟩ =
      some ⟨t, h, (if t h = 0 then [] else (getProc? procs k).getD []) ++ rest⟩ := by
  by_cases hz : t h = 0
  · simp [step, hz]
  · cases hg : getProc? procs k <;> simp [step, hz, hg]

private theorem step_dyn (procs : List Body) (t : Tape) (h : Int) (n : Nat) (rest : Body) :
    step procs ⟨t, h, .dynCall n :: rest⟩ = some
      ⟨t, h + (n : Int), (if t (h + (n : Int)) = 0 then [] else callTarget procs (t h)) ++
        .schedMove n :: rest⟩ := by
  by_cases hz : t (h + (n : Int)) = 0
  · simp [step, hz]
  · by_cases hk : 0 ≤ t h
    · cases hg : getProc? procs (t h).toNat <;> simp [step, callTarget, hz, hk, hg]
    · simp [step, callTarget, hz, hk]

def stepState (procs : List Body) (c : State) : Option State :=
  match c.pending with
  | [] => none
  | .add d :: rest => some ⟨(c.head, d) :: c.writes, c.head, rest⟩
  | .move d :: rest => some ⟨c.writes, c.head + d, rest⟩
  | .schedMove n :: rest => some ⟨c.writes, c.head - (n : Int), rest⟩
  | .staticCall k :: rest =>
    let body := if c.writes.read c.head = 0 then [] else (getProc? procs k).getD []
    some ⟨c.writes, c.head, body ++ rest⟩
  | .dynCall n :: rest =>
    let head := c.head + (n : Int)
    let body := if c.writes.read head = 0 then [] else callTarget procs (c.writes.read c.head)
    some ⟨c.writes, head, body ++ .schedMove n :: rest⟩

theorem stepState_spec {procs : List Body} {c d : State}
    (h : stepState procs c = some d) : step procs c.config = some d.config := by
  rcases c with ⟨t, x, p⟩
  cases p with
  | nil => simp [stepState] at h
  | cons i p =>
    cases i <;> simp only [stepState, Option.some.injEq] at h <;> subst d
    · rfl
    · rfl
    · exact step_static procs t.read x _ p
    · exact step_dyn procs t.read x _ p
    · rfl

inductive Test where
  | guard
  | dynamic (selectorAddr selector : Int)

structure Observation where
  addr : Int
  value : Int
  test : Test

private def dynamicBody (procs : List Body) (guard selector : Int) : Body :=
  if guard = 0 then [] else callTarget procs selector

def Observation.agrees (procs : List Body) (obs : Observation) (delta : Tape) : Prop :=
  match obs.test with
  | .guard => (obs.value + delta obs.addr = 0) ↔ (obs.value = 0)
  | .dynamic a v => dynamicBody procs (obs.value + delta obs.addr) (v + delta a) =
    dynamicBody procs obs.value v

def observations (procs : List Body) (c : Config) : List Observation :=
  match c.pending with
  | .staticCall k :: _ =>
    if ((getProc? procs k).getD []).isEmpty then [] else
      [⟨c.head, c.tape c.head, .guard⟩]
  | .dynCall n :: _ =>
    let addr := c.head + (n : Int)
    [⟨addr, c.tape addr, .dynamic c.head (c.tape c.head)⟩]
  | _ => []

def perturb (c : Config) (delta : Tape) : Config :=
  ⟨fun a => c.tape a + delta a, c.head, c.pending⟩

private theorem perturb_add (t delta : Tape) (h v : Int) :
    Tape.add (fun a => t a + delta a) h v = fun a => t.add h v a + delta a := by
  funext a
  by_cases e : a = h <;> simp [Tape.add, e] <;> omega

private theorem step_replay (procs : List Body) (c : Config) (delta : Tape)
    (hag : ∀ o ∈ observations procs c, o.agrees procs delta) :
    step procs (perturb c delta) = (step procs c).map (fun d => perturb d delta) := by
  rcases c with ⟨t, h, p⟩
  cases p with
  | nil => rfl
  | cons i rest =>
    cases i with
    | add d => simp [step, perturb, perturb_add]
    | move d => rfl
    | schedMove n => rfl
    | staticCall k =>
      simp only [perturb, step_static, Option.map_some]
      by_cases hempty : ((getProc? procs k).getD []).isEmpty = true
      · have hb : (getProc? procs k).getD [] = [] := List.isEmpty_iff.mp hempty
        simp [hb]
      · have ha := hag ⟨h, t h, .guard⟩ (by simp [observations, hempty])
        have hz : (t h + delta h = 0) ↔ t h = 0 := ha
        simp [hz]
    | dynCall n =>
      simp only [perturb, step_dyn, Option.map_some]
      have ha := hag ⟨h + (n : Int), t (h + (n : Int)), .dynamic h (t h)⟩ (by simp [observations])
      have hb : dynamicBody procs (t (h + (n : Int)) + delta (h + (n : Int))) (t h + delta h) =
          dynamicBody procs (t (h + (n : Int))) (t h) := ha
      unfold dynamicBody at hb
      rw [hb]

private def allowedHead (allow : Instr → Bool) : Body → Bool
  | [] => false
  | i :: _ => allow i

private theorem allowedHead_append {allow : Instr → Bool} {pending suffix : Body}
    (h : allowedHead allow pending = true) : allowedHead allow (pending ++ suffix) = true := by
  cases pending with
  | nil => simp [allowedHead] at h
  | cons _ _ => exact h

/-- Exact execution steps where each instruction satisfies `allow`. -/
inductive GuardedSteps (procs : List Body) (allow : Instr → Bool) : Nat → Config → Config → Prop
  | refl (c : Config) : GuardedSteps procs allow 0 c c
  | tail {n c d e} : allowedHead allow c.pending = true → step procs c = some d →
      GuardedSteps procs allow n d e → GuardedSteps procs allow (n + 1) c e

namespace GuardedSteps

private theorem toStepN {p : List Body} {allow : Instr → Bool} {n : Nat} {c d : Config}
    (h : GuardedSteps p allow n c d) : StepN p n c d := by
  induction h with
  | refl _ => exact .refl _
  | tail _ hs _ ih => exact .tail hs ih

private theorem single {p : List Body} {allow : Instr → Bool} {c d : Config}
    (ha : allowedHead allow c.pending = true) (hs : step p c = some d) : GuardedSteps p allow 1 c d :=
  .tail ha hs (.refl d)

private theorem trans {p : List Body} {allow : Instr → Bool} {n m : Nat} {c d e : Config}
    (h : GuardedSteps p allow n c d) (ht : GuardedSteps p allow m d e) : GuardedSteps p allow (n + m) c e := by
  induction h with
  | refl _ => simpa using ht
  | tail ha hs _ ih => simpa [Nat.add_right_comm, Nat.add_assoc] using GuardedSteps.tail ha hs (ih ht)

private theorem take {p : List Body} {allow : Instr → Bool} {n m : Nat} {c d : Config}
    (h : GuardedSteps p allow n c d) (hm : m ≤ n) : ∃ e, GuardedSteps p allow m c e := by
  induction h generalizing m with
  | refl c =>
    have he : m = 0 := by omega
    subst m
    exact ⟨c, .refl c⟩
  | tail ha hs _ ih =>
    cases m with
    | zero => exact ⟨_, .refl _⟩
    | succ m =>
      obtain ⟨e, he⟩ := ih (m := m) (by omega)
      exact ⟨e, .tail ha hs he⟩

private def frameConfig (c : Config) (suffix : Body) : Config :=
  ⟨c.tape, c.head, c.pending ++ suffix⟩

private theorem frame {p : List Body} {allow : Instr → Bool} {n : Nat} {c d : Config}
    (h : GuardedSteps p allow n c d) (suffix : Body) :
    GuardedSteps p allow n (frameConfig c suffix) (frameConfig d suffix) := by
  induction h with
  | refl _ => exact .refl _
  | @tail n c d e ha hs _ ih =>
    cases c
    cases d
    exact .tail (allowedHead_append ha) (StepN.step_append hs) ih

end GuardedSteps

/-- Arbitrarily long execution prefixes composed only of allowed instructions. -/
def RunsForever (procs : List Body) (allow : Instr → Bool) (c : Config) : Prop :=
  ∀ n : Nat, ∃ d : Config, GuardedSteps procs allow n c d

private theorem runsForever_of_invariant {p : List Body} {allow : Instr → Bool} (I : Config → Prop)
    (advance : ∀ c, I c → ∃ k d, GuardedSteps p allow (k + 1) c d ∧ I d)
    {c : Config} (hc : I c) : RunsForever p allow c := by
  intro n
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    obtain ⟨k, d, hstep, hd⟩ := advance c hc
    by_cases hn : n ≤ k + 1
    · exact hstep.take hn
    · let m := n - (k + 1)
      obtain ⟨e, he⟩ := ih m (by dsimp [m]; omega) hd
      have hs := hstep.trans he
      have hl : k + 1 + m = n := by dsimp [m]; omega
      rw [hl] at hs
      exact ⟨e, hs⟩

private theorem RunsForever.step {p : List Body} {allow : Instr → Bool} {c d : Config}
    (ha : allowedHead allow c.pending = true) (hs : step p c = some d)
    (h : RunsForever p allow d) : RunsForever p allow c := by
  intro n
  cases n with
  | zero => exact ⟨c, .refl c⟩
  | succ n =>
    obtain ⟨e, he⟩ := h n
    exact ⟨e, .tail ha hs he⟩

private def Replay (procs : List Body) (allow : Instr → Bool) (n : Nat) (c e : State) (obs : List Observation) : Prop :=
  ∀ delta : Tape, (∀ o ∈ obs, o.agrees procs delta) →
    GuardedSteps procs allow n (perturb c.config delta) (perturb e.config delta)

private theorem Replay.next {procs : List Body} {allow : Instr → Bool} {n : Nat} {c d e : State}
    {obs : List Observation} (h : Replay procs allow n c d obs) (hs : stepState procs d = some e)
    (hd : allowedHead allow d.pending = true) :
    Replay procs allow (n + 1) c e (observations procs d.config ++ obs) := by
  intro delta ha
  have hstep := step_replay procs d.config delta fun o ho => ha o (List.mem_append_left _ ho)
  rw [stepState_spec hs] at hstep
  exact (h delta fun o ho => ha o (List.mem_append_right _ ho)).trans (GuardedSteps.single hd hstep)

/-- There is no finite execution from this configuration to empty pending work. -/
def NoHalt (procs : List Body) (c : Config) : Prop :=
  ∀ {n d}, StepN procs n c d → d.pending ≠ []

private theorem after_halt_of_steps {p : List Body} {c d e : Config} {k n : Nat}
    (hrun : StepN p k c d) (hhalt : StepN p n c e) (hp : e.pending = []) :
    ∃ m, m + k = n ∧ StepN p m d e := by
  induction hrun generalizing n with
  | refl _ => exact ⟨n, by simp, hhalt⟩
  | @tail k c c₁ d hs hrun ih =>
    cases hhalt with
    | refl => simp [StepN.halting_step_none hp] at hs
    | tail hs' ht =>
      rw [hs] at hs'
      cases hs'
      obtain ⟨m, hm, hrest⟩ := ih ht
      exact ⟨m, by omega, hrest⟩

theorem RunsForever.noHalt {p : List Body} {allow : Instr → Bool} {c : Config}
    (h : RunsForever p allow c) : NoHalt p c := by
  intro n e he hh
  obtain ⟨d, hd⟩ := h (n + 1)
  obtain ⟨m, hm, _⟩ := after_halt_of_steps hd.toStepN he hh
  omega

theorem noHalt_of_invariant {p : List Body} (I : Config → Prop)
    (advance : ∀ c, I c → ∃ k d, StepN p (k + 1) c d ∧ I d)
    {c : Config} (hc : I c) : NoHalt p c := by
  intro n d hs hz
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    obtain ⟨k, e, he, hnext⟩ := advance c hc
    obtain ⟨m, hm, hd⟩ := after_halt_of_steps he hs hz
    exact ih m (by omega) hnext hd

private def guardStable (v d : Int) : Bool :=
  d == 0 || (v != 0 && (decide (0 < v ∧ 0 < d) || decide (v < 0 ∧ d < 0) || v % d != 0))

private def targetStable (procs : List Body) (v d : Int) : Bool :=
  d == 0 || decide (v < 0 ∧ d < 0) || decide ((procs.length : Int) ≤ v ∧ 0 < d)

private def stationaryOK (procs : List Body) (obs : Observation) (d : Tape) : Bool :=
  let guard := obs.value
  let shift := d obs.addr
  match obs.test with
  | .guard => guardStable guard shift
  | .dynamic a v =>
    let stableTarget := targetStable procs v (d a)
    let guardZero := guard == 0 && shift == 0
    let noTarget := (callTarget procs v).isEmpty && stableTarget
    guardZero || noTarget || (guardStable guard shift && stableTarget)

private theorem guardStable_sound {v d : Int} (h : guardStable v d = true) (i : Nat) :
    (v + (i : Int) * d = 0) ↔ v = 0 := by
  simp only [guardStable, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · simp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ⟨h0, (hp | hn) | hm⟩
  · have hprod := Int.mul_nonneg (Int.natCast_nonneg i) (Int.le_of_lt hp.2)
    omega
  · have hprod := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) (Int.le_of_lt hn.2)
    omega
  · constructor
    · intro he
      have hv : v = -((i : Int) * d) := by omega
      have hd : d ∣ v := by rw [hv, Int.dvd_neg]; exact Int.dvd_mul_left i d
      exact False.elim (hm (Int.emod_eq_zero_of_dvd hd))
    · omega

private theorem callTarget_large (p : List Body) {k : Int} (hk : (p.length : Int) ≤ k) :
    callTarget p k = [] := by
  have hn : 0 ≤ k := by omega
  have hi : p.length ≤ k.toNat := by omega
  simp [callTarget, hn, getProc?, List.getElem?_eq_none hi]

private theorem targetStable_sound {p : List Body} {v d : Int}
    (h : targetStable p v d = true) (i : Nat) : callTarget p (v + (i : Int) * d) = callTarget p v := by
  simp only [targetStable, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (rfl | hn) | hp
  · simp
  · have hprod := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) (Int.le_of_lt hn.2)
    have hn' : ¬ 0 ≤ v + (i : Int) * d := by omega
    simp [callTarget, hn', show ¬ 0 ≤ v by omega]
  · have hprod := Int.mul_nonneg (Int.natCast_nonneg i) (Int.le_of_lt hp.2)
    rw [callTarget_large p (by omega), callTarget_large p hp.1]

private theorem stationaryOK_sound {p : List Body} {o : Observation} {d : Tape}
    (h : stationaryOK p o d = true) (i : Nat) : o.agrees p (fun a => (i : Int) * d a) := by
  rcases o with ⟨a, guard, kind⟩
  cases kind with
  | guard => exact guardStable_sound h i
  | dynamic b v =>
    simp only [stationaryOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Observation.agrees, dynamicBody]
    rcases h with (⟨hg, hd⟩ | ⟨hn, hs⟩) | ⟨hg, hs⟩
    · simp [hg, hd]
    · simp [targetStable_sound hs i, List.isEmpty_iff.mp hn]
    · simp [guardStable_sound hg i, targetStable_sound hs i]

private theorem stationary_cycle {p : List Body} {allow : Instr → Bool} {c e : State} {obs : List Observation}
    {k : Nat} {suffix : Body} (hrun : Replay p allow (k + 1) c e obs)
    (hpending : e.pending = c.pending ++ suffix) (hhead : e.head = c.head)
    (hok : obs.all (fun o => stationaryOK p o (fun a => e.writes.read a - c.writes.read a)) = true)
    (rest : Body) : RunsForever p allow ⟨c.writes.read, c.head, c.pending ++ rest⟩ := by
  let delta : Tape := fun a => e.writes.read a - c.writes.read a
  let tape (i : Nat) : Tape := fun a => c.writes.read a + (i : Int) * delta a
  let I (r : Config) : Prop := ∃ (i : Nat) (tail : Body),
    r = ⟨tape i, c.head, c.pending ++ tail⟩
  apply runsForever_of_invariant I
  · intro r hr
    obtain ⟨i, tail, rfl⟩ := hr
    have hs := hrun (fun a => (i : Int) * delta a) fun o ho =>
      stationaryOK_sound (List.all_eq_true.mp hok o ho) i
    have ht : (fun a => e.writes.read a + (i : Int) * delta a) = tape (i + 1) := by
      funext a
      simp only [tape, Int.natCast_succ, Int.add_mul, Int.one_mul]
      dsimp [delta]
      omega
    change GuardedSteps p allow (k + 1) ⟨tape i, c.head, c.pending⟩
      ⟨fun a => e.writes.read a + (i : Int) * delta a, e.head, e.pending⟩ at hs
    rw [ht, hhead, hpending] at hs
    exact ⟨k, _, by simpa only [GuardedSteps.frameConfig, List.append_assoc] using hs.frame tail, ⟨i + 1, suffix ++ tail, rfl⟩⟩
  · exact ⟨0, rest, by simp [tape]⟩

private def shift (c : Config) (s : Int) : Config :=
  ⟨fun a => c.tape (a - s), c.head + s, c.pending⟩

private theorem shift_add (t : Tape) (h v s : Int) :
    Tape.add (fun a => t (a - s)) (h + s) v = fun a => t.add h v (a - s) := by
  funext a
  have he : a = h + s ↔ a - s = h := by omega
  simp [Tape.add, he]

private theorem step_shift (p : List Body) (c : Config) (s : Int) :
    step p (shift c s) = (step p c).map (fun d => shift d s) := by
  rcases c with ⟨t, h, pending⟩
  cases pending with
  | nil => rfl
  | cons i rest =>
    cases i with
    | add d => simp [step, shift, shift_add]
    | move d => simp [step, shift, Int.add_right_comm]
    | schedMove n =>
      have he : h + s - (n : Int) = h - (n : Int) + s := by omega
      simp [step, shift, he]
    | staticCall k =>
      have he : h + s - s = h := by omega
      simp [shift, step_static, he]
    | dynCall n =>
      have he : h + s + (n : Int) - s = h + (n : Int) := by omega
      have he' : h + s - s = h := by omega
      simp [shift, step_dyn, he, he', Int.add_right_comm]

private theorem GuardedSteps.shift {p : List Body} {allow : Instr → Bool} {c d : Config} {n : Nat}
    (h : GuardedSteps p allow n c d) (s : Int) : GuardedSteps p allow n (shift c s) (shift d s) := by
  induction h with
  | refl _ => exact .refl _
  | tail ha hs _ ih =>
    exact .tail ha (by rw [step_shift, hs]; rfl) ih

private def forward (s bound a : Int) : Bool :=
  if s < 0 then decide (a ≤ bound) else decide (bound ≤ a)

private theorem forward_advance {s b a : Int} (ha : forward s b a = true) :
    forward s b (a + s) = true := by
  by_cases hs : s < 0 <;> simp [forward, hs] at ha ⊢ <;> omega

private theorem read_eq_zero {t : TapeLog} {a : Int} (h : a ∉ t.map Prod.fst) : t.read a = 0 := by
  induction t with
  | nil => rfl
  | cons pair t ih =>
    rcases pair with ⟨b, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [TapeLog.read, h.1, ih h.2]

private def shiftedTapeOK (c e : State) (s bound : Int) : Bool :=
  let keys := c.writes.map Prod.fst ++ e.writes.map (fun w => w.1 - s)
  keys.all fun a => !forward s bound a || (c.writes.read a == e.writes.read (a + s))

private theorem shiftedTapeOK_sound {c e : State} {s b : Int} (h : shiftedTapeOK c e s b = true)
    {a : Int} (ha : forward s b a = true) : c.writes.read a = e.writes.read (a + s) := by
  let keys := c.writes.map Prod.fst ++ e.writes.map (fun w => w.1 - s)
  by_cases hm : a ∈ keys
  · have hh := List.all_eq_true.mp h a hm
    simpa [ha] using hh
  · have hc : a ∉ c.writes.map Prod.fst := fun hin => hm (List.mem_append_left _ hin)
    have he : a + s ∉ e.writes.map Prod.fst := by
      intro hin
      obtain ⟨w, hw, hw'⟩ := List.mem_map.mp hin
      exact hm (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, by omega⟩))
    rw [read_eq_zero hc, read_eq_zero he]

private def movingOK (p : List Body) (s bound : Int) (o : Observation) : Bool :=
  let guardKnown := forward s bound o.addr
  match o.test with
  | .guard => guardKnown
  | .dynamic a v =>
    let targetKnown := forward s bound a
    (guardKnown && o.value == 0) || (targetKnown && (callTarget p v).isEmpty) ||
      (guardKnown && targetKnown)

private theorem movingOK_sound {p : List Body} {s bound : Int} {o : Observation} {d : Tape}
    (h : movingOK p s bound o = true) (hd : ∀ a, forward s bound a = true → d a = 0) :
    o.agrees p d := by
  rcases o with ⟨a, guard, kind⟩
  cases kind with
  | guard =>
    simp [Observation.agrees, hd a h]
  | dynamic b v =>
    simp only [movingOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Observation.agrees, dynamicBody]
    rcases h with (⟨ha, hg⟩ | ⟨hb, ht⟩) | ⟨ha, hb⟩
    · simp [hd a ha, hg]
    · simp [hd b hb, List.isEmpty_iff.mp ht]
    · simp [hd a ha, hd b hb]

private theorem moving_cycle {p : List Body} {allow : Instr → Bool} {c e : State} {obs : List Observation}
    {k : Nat} {suffix : Body} (hrun : Replay p allow (k + 1) c e obs)
    (hpending : e.pending = c.pending ++ suffix) (s bound : Int) (hhead : e.head = c.head + s)
    (hobs : obs.all (movingOK p s bound) = true)
    (htape : shiftedTapeOK c e s bound = true) (rest : Body) :
    RunsForever p allow ⟨c.writes.read, c.head, c.pending ++ rest⟩ := by
  let I (r : Config) : Prop := ∃ (j : Int) (t : Tape) (tail : Body),
    r = shift ⟨t, c.head, c.pending ++ tail⟩ j ∧
      ∀ a, forward s bound a = true → t a = c.writes.read a
  apply runsForever_of_invariant I
  · intro r hr
    obtain ⟨j, t, tail, rfl, ht⟩ := hr
    let delta : Tape := fun a => t a - c.writes.read a
    have ha {a : Int} (h : forward s bound a = true) : delta a = 0 := by simp [delta, ht a h]
    have hc : (perturb c.config delta).tape = t := by
      funext a
      dsimp [perturb, State.config, delta]
      omega
    have hs := hrun delta fun o ho => by
      exact movingOK_sound (List.all_eq_true.mp hobs o ho) (fun _ hf => ha hf)
    change GuardedSteps p allow (k + 1) ⟨(perturb c.config delta).tape, c.head, c.pending⟩
      ⟨fun a => e.writes.read a + delta a, e.head, e.pending⟩ at hs
    rw [hc, hhead, hpending] at hs
    have hframed := hs.frame tail
    have hexec := GuardedSteps.shift hframed j
    let t' : Tape := fun a => e.writes.read (a + s) + delta (a + s)
    have hend : shift ⟨fun a => e.writes.read a + delta a, c.head + s,
        (c.pending ++ suffix) ++ tail⟩ j = shift ⟨t', c.head, c.pending ++ (suffix ++ tail)⟩ (j + s) := by
      simp only [shift, t', List.append_assoc]
      have hh : c.head + s + j = c.head + (j + s) := by omega
      have ht' : (fun a => e.writes.read (a - j) + delta (a - j)) =
          fun a => e.writes.read (a - (j + s) + s) + delta (a - (j + s) + s) := by
        funext a
        have he : a - j = a - (j + s) + s := by omega
        rw [← he]
      rw [hh, ht']
    exact ⟨k, _, hexec, j + s, t', suffix ++ tail, hend, fun a hf => by
      simp [t', ha (forward_advance hf), ← shiftedTapeOK_sound htape hf]⟩
  · refine ⟨0, c.writes.read, rest, ?_, fun _ _ => rfl⟩
    simp [shift]

private def bodyPrefix (body pending : Body) : Bool :=
  decide (pending.take body.length = body)

private theorem prefix_sound {body pending : Body} (h : bodyPrefix body pending = true) :
    ∃ tail, pending = body ++ tail := by
  have he : pending.take body.length = body := of_decide_eq_true h
  exact ⟨pending.drop body.length, by simpa only [he] using (List.take_append_drop body.length pending).symm⟩

private def traceBound (p : List Body) (s : Int) (initialHead : Int) (obs : List Observation) : Int :=
  let restrictive := if s < 0 then (max : Int → Int → Int) else min
  let permissive := if s < 0 then (min : Int → Int → Int) else max
  let required (o : Observation) := match o.test with
    | .guard => o.addr
    | .dynamic a v =>
      if o.value = 0 then
        if (callTarget p v).isEmpty then permissive o.addr a else o.addr
      else
        if (callTarget p v).isEmpty then a else restrictive o.addr a
  match obs with
  | [] => initialHead
  | o :: rest => rest.foldl (fun bound q => restrictive bound (required q)) (required o)

private def loopEnd (procs : List Body) (c e : State) (obs : List Observation) : Bool :=
  bodyPrefix c.pending e.pending &&
    if e.head = c.head then
      obs.all (fun o => stationaryOK procs o (fun a => e.writes.read a - c.writes.read a))
    else
      let s := e.head - c.head
      let bound := traceBound procs s c.head obs
      obs.all (movingOK procs s bound) && shiftedTapeOK c e s bound

private theorem loopEnd_sound {procs : List Body} {allow : Instr → Bool}
    {c e : State} {obs : List Observation} {k : Nat}
    (hrun : Replay procs allow (k + 1) c e obs) (h : loopEnd procs c e obs = true)
    (rest : Body) : RunsForever procs allow ⟨c.writes.read, c.head, c.pending ++ rest⟩ := by
  simp only [loopEnd, Bool.and_eq_true] at h
  obtain ⟨hpre, hcheck⟩ := h
  obtain ⟨tail, hp⟩ := prefix_sound hpre
  by_cases hes : e.head = c.head
  · simp only [hes, ite_true] at hcheck
    exact stationary_cycle hrun hp hes hcheck rest
  · simp only [hes, ite_false, Bool.and_eq_true] at hcheck
    exact moving_cycle hrun hp (e.head - c.head) _ (by omega) hcheck.1 hcheck.2 rest

private def loopRun (procs : List Body) (allow : Instr → Bool) (first : State) :
    Nat → State → List Observation → Bool
  | 0, _, _ => false
  | n + 1, current, seen =>
    allowedHead allow current.pending &&
      match stepState procs current with
      | none => false
      | some next =>
        let seen' := observations procs current.config ++ seen
        loopEnd procs first next seen' || loopRun procs allow first n next seen'

private theorem loopRun_sound {procs : List Body} {allow : Instr → Bool}
    {first current : State} {seen : List Observation}
    {n fuel : Nat} (hr : Replay procs allow n first current seen)
    (h : loopRun procs allow first fuel current seen = true) (rest : Body) :
    RunsForever procs allow ⟨first.writes.read, first.head, first.pending ++ rest⟩ := by
  induction fuel generalizing current seen n with
  | zero => simp [loopRun] at h
  | succ fuel ih =>
    simp only [loopRun, Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    split at h
    · simp at h
    · rename_i next hs
      simp only [Bool.or_eq_true] at h
      rcases h with hend | hrest
      · exact loopEnd_sound (hr.next hs ha) hend rest
      · exact ih (hr.next hs ha) hrest

private def guardedLoopHere (procs : List Body) (allow : Instr → Bool) (c : State) (fuel : Nat) : Bool :=
  procs.any fun b =>
    let entry := { c with pending := b }
    bodyPrefix b c.pending && loopRun procs allow entry fuel entry []

private theorem guardedLoopHere_sound {procs : List Body} {allow : Instr → Bool} {c : State} {fuel : Nat}
    (h : guardedLoopHere procs allow c fuel = true) : RunsForever procs allow c.config := by
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hpre, hloop⟩ := hb
  obtain ⟨tail, ht⟩ := prefix_sound hpre
  have hc : c.config = ⟨c.writes.read, c.head, b ++ tail⟩ := by simp [State.config, ht]
  rw [hc]
  exact @loopRun_sound procs allow { c with pending := b } { c with pending := b } [] 0 fuel
    (fun _ _ => .refl _) hloop tail

def loopHere (procs : List Body) (c : State) (fuel : Nat) : Bool :=
  guardedLoopHere procs (fun _ => true) c fuel

theorem loopHere_sound {procs : List Body} {c : State} {fuel : Nat}
    (h : loopHere procs c fuel = true) : NoHalt procs c.config :=
  (guardedLoopHere_sound h).noHalt

/-- Search for a repeatable prefix that uses only allowed instructions. -/
def checkRunsForever (procs : List Body) (allow : Instr → Bool) (loopFuel : Nat) : Nat → State → Bool
  | 0, c => guardedLoopHere procs allow c loopFuel
  | n + 1, c => guardedLoopHere procs allow c loopFuel ||
    (allowedHead allow c.pending && match stepState procs c with
      | none => false
      | some d => checkRunsForever procs allow loopFuel n d)

theorem checkRunsForever_sound {procs : List Body} {allow : Instr → Bool} {fuel loopFuel : Nat} {c : State}
    (h : checkRunsForever procs allow loopFuel fuel c = true) : RunsForever procs allow c.config := by
  induction fuel generalizing c with
  | zero => exact guardedLoopHere_sound h
  | succ n ih =>
    simp only [checkRunsForever, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, h⟩
    · exact guardedLoopHere_sound h
    · split at h
      · simp at h
      · rename_i d hs
        exact RunsForever.step ha (stepState_spec hs) (ih h)

private def marker : Instr := .staticCall 0

private def withoutMarker : Instr → Bool := fun i => decide (i ≠ marker)

private def replaceMarker (suffix body : Body) : Body :=
  body.flatMap fun i => if i = marker then suffix else [i]

private theorem replaceMarker_cons {i : Instr} (hi : i ≠ marker) (suffix rest : Body) :
    replaceMarker suffix (i :: rest) = i :: replaceMarker suffix rest := by
  simp [replaceMarker, hi]

private theorem replaceMarker_eq_self {body : Body} (h : marker ∉ body) (suffix : Body) :
    replaceMarker suffix body = body := by
  induction body with
  | nil => rfl
  | cons i rest ih =>
    have hin : marker ∉ rest := fun hmem => h (List.mem_cons_of_mem _ hmem)
    have hi : i ≠ marker := fun he => h (he ▸ List.mem_cons_self)
    rw [replaceMarker_cons hi, ih hin]

private def replaceConfig (suffix : Body) (c : Config) : Config :=
  ⟨c.tape, c.head, replaceMarker suffix c.pending⟩

private theorem getProc_replaceMarker (p : List Body) (suffix : Body) (k : Nat) :
    (getProc? (p.map (replaceMarker suffix)) k).getD [] =
      replaceMarker suffix ((getProc? p k).getD []) := by
  simp only [getProc?, List.getElem?_map]
  cases p[k]? <;> rfl

private theorem callTarget_replaceMarker (p : List Body) (suffix : Body) (k : Int) :
    callTarget (p.map (replaceMarker suffix)) k = replaceMarker suffix (callTarget p k) := by
  unfold callTarget
  split
  · exact getProc_replaceMarker p suffix _
  · rfl

private theorem step_replaceMarker {p : List Body} {c : Config} (suffix : Body)
    (ha : allowedHead withoutMarker c.pending = true) :
    step (p.map (replaceMarker suffix)) (replaceConfig suffix c) =
      (step p c).map (replaceConfig suffix) := by
  rcases c with ⟨t, h, body⟩
  cases body with
  | nil => simp [allowedHead] at ha
  | cons i rest =>
    have hi : i ≠ marker := of_decide_eq_true ha
    simp only [replaceConfig, replaceMarker_cons hi]
    cases i with
    | add d => rfl
    | move d => rfl
    | schedMove n => rfl
    | staticCall k =>
      simp only [step_static, Option.map_some, getProc_replaceMarker]
      split <;> simp [replaceConfig, replaceMarker, List.flatMap_append]
    | dynCall n =>
      simp only [step_dyn, Option.map_some, callTarget_replaceMarker]
      split <;> simp [replaceConfig, replaceMarker, marker, List.flatMap_append]

private theorem GuardedSteps.replaceMarker {p : List Body} {c d : Config} {n : Nat}
    (h : GuardedSteps p withoutMarker n c d) (suffix : Body) :
    StepN (p.map (replaceMarker suffix)) n (replaceConfig suffix c) (replaceConfig suffix d) := by
  induction h with
  | refl _ => exact .refl _
  | tail ha hs _ ih =>
    have hstep := step_replaceMarker (p := p) suffix ha
    rw [hs] at hstep
    exact .tail hstep ih

/-- Search for a repeatable prefix that cannot reach either its own continuation or
    a continuation of a recursive call. Static call zero serves as a temporary marker. -/
def checkDivergesPrefix (prefixBody : Body) (loopFuel entryFuel : Nat) : Bool :=
  let body := prefixBody ++ [marker]
  checkRunsForever [body] withoutMarker loopFuel entryFuel ⟨[], 0, body⟩

theorem checkDivergesPrefix_sound {prefixBody : Body} {loopFuel entryFuel : Nat}
    (h : checkDivergesPrefix prefixBody loopFuel entryFuel = true)
    (hmarker : Instr.staticCall 0 ∉ prefixBody) (suffix : Body) :
    NoHalt [prefixBody ++ suffix] ⟨Tape.zero, 0, prefixBody ++ suffix⟩ := by
  have hrepl : replaceMarker suffix (prefixBody ++ [marker]) = prefixBody ++ suffix := by
    change marker ∉ prefixBody at hmarker
    have he := replaceMarker_eq_self hmarker suffix
    unfold replaceMarker at he ⊢
    simp [List.flatMap_append, he]
  intro n d hs hhalt
  obtain ⟨r, hr⟩ := checkRunsForever_sound h (n + 1)
  have he := hr.replaceMarker suffix
  change StepN ([prefixBody ++ [marker]].map (replaceMarker suffix)) (n + 1)
    ⟨Tape.zero, 0, replaceMarker suffix (prefixBody ++ [marker])⟩ _ at he
  simp only [List.map_cons, hrepl, List.map_nil] at he
  obtain ⟨m, hm, _⟩ := after_halt_of_steps he hs hhalt
  omega

/-- Search from a finite state for a repeatable bodyPrefix. A failed search is inconclusive. -/
def checkDivergesFrom (procs : List Body) (loopFuel : Nat) : Nat → State → Bool
  | 0, c => loopHere procs c loopFuel
  | n + 1, c => loopHere procs c loopFuel ||
    match stepState procs c with
    | none => false
    | some d => checkDivergesFrom procs loopFuel n d

private theorem noHalt_step {p : List Body} {c d : Config} (hs : step p c = some d)
    (h : NoHalt p d) : NoHalt p c := by
  intro n e hr hz
  cases hr with
  | refl => simp [StepN.halting_step_none hz] at hs
  | tail hs' ht =>
    rw [hs] at hs'
    cases hs'
    exact h ht hz

theorem checkDivergesFrom_sound {procs : List Body} {fuel loopFuel : Nat} {c : State}
    (h : checkDivergesFrom procs loopFuel fuel c = true) : NoHalt procs c.config := by
  induction fuel generalizing c with
  | zero => exact loopHere_sound h
  | succ n ih =>
    simp only [checkDivergesFrom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact loopHere_sound h
    · split at h
      · simp at h
      · rename_i d hs
        exact noHalt_step (stepState_spec hs) (ih h)

/-- Test for a repeatable prefix after taking exactly `entryFuel` steps. -/
def checkDivergesAt (procs : List Body) (loopFuel : Nat) : Nat → State → Bool
  | 0, c => loopHere procs c loopFuel
  | n + 1, c =>
    match stepState procs c with
    | none => false
    | some d => checkDivergesAt procs loopFuel n d

theorem checkDivergesAt_sound {procs : List Body} {entryFuel loopFuel : Nat} {c : State}
    (h : checkDivergesAt procs loopFuel entryFuel c = true) : NoHalt procs c.config := by
  induction entryFuel generalizing c with
  | zero => exact loopHere_sound h
  | succ n ih =>
    simp only [checkDivergesAt] at h
    split at h
    · simp at h
    · rename_i d hs
      exact noHalt_step (stepState_spec hs) (ih h)

/-- Run until a halt or the step limit. -/
def haltWithin (procs : List Body) : Nat → State → Option Int
  | 0, c => if c.pending.isEmpty then some (c.writes.read c.head) else none
  | n + 1, c =>
    match stepState procs c with
    | none => some (c.writes.read c.head)
    | some d => haltWithin procs n d

private theorem stepState_none {procs : List Body} {c : State} (h : stepState procs c = none) :
    c.pending = [] := by
  rcases c with ⟨t, x, p⟩
  cases p with
  | nil => rfl
  | cons i p => cases i <;> simp [stepState] at h

theorem haltWithin_sound {procs : List Body} {fuel : Nat} {c : State} {z : Int}
    (h : haltWithin procs fuel c = some z) :
    ∃ n e, StepN procs n c.config e ∧ e.pending = [] ∧ e.tape e.head = z := by
  induction fuel generalizing c with
  | zero =>
    simp only [haltWithin] at h
    split at h
    · rename_i hp
      exact ⟨0, c.config, .refl _, List.isEmpty_iff.mp hp, Option.some.inj h⟩
    · simp at h
  | succ n ih =>
    simp only [haltWithin] at h
    split at h
    · rename_i hp
      exact ⟨0, c.config, .refl _, stepState_none hp, Option.some.inj h⟩
    · rename_i d hs
      obtain ⟨m, e, hm, hp, hz⟩ := ih h
      exact ⟨m + 1, e, .tail (stepState_spec hs) hm, hp, hz⟩

/-- Check for a halt at or below `bound`, or certify a repeatable execution prefix. -/
def checkFrom (fuel : Nat) (bound : Int) (procs : List Body) (c : State) : Bool :=
  match haltWithin procs fuel c with
  | some out => decide (out ≤ bound)
  | none => checkDivergesFrom procs (2 * fuel) (3 * fuel) c

theorem checkFrom_sound {fuel : Nat} {bound z : Int} {procs : List Body} {c : State}
    {n : Nat} {d : Config} (h : checkFrom fuel bound procs c = true)
    (hs : StepN procs n c.config d) (hp : d.pending = []) (hz : d.tape d.head = z) : z ≤ bound := by
  unfold checkFrom at h
  split at h
  · rename_i out hr
    obtain ⟨m, e, hm, hpe, he⟩ := haltWithin_sound hr
    obtain ⟨_, rfl⟩ := StepN.halted_unique_steps hm hpe hs hp
    rw [← hz, he]
    exact of_decide_eq_true h
  · exact (checkDivergesFrom_sound h hs hp).elim

/-- Check an input-free execution from the initial configuration at input zero. -/
def checkProgram (fuel : Nat) (bound : Int) (p : Program) : Bool :=
  checkFrom fuel bound p.procs ⟨[], 0, (getProc? p.procs 0).getD []⟩

theorem checkProgram_sound {fuel : Nat} {bound z : Int} {p : Program}
    {n : Nat} {d : Config} (h : checkProgram fuel bound p = true) (hi : p.xMode = false)
    (hs : StepN p.procs n (initConfig p 0) d) (hp : d.pending = []) (hz : d.tape d.head = z) :
    z ≤ bound := by
  have he : initConfig p 0 = State.config ⟨[], 0, (getProc? p.procs 0).getD []⟩ := by
    simp [initConfig, State.config, TapeLog.read, Tape.init, hi]
    rfl
  rw [he] at hs
  exact checkFrom_sound h hs hp hz

private def alphabet : List Symbol := [.plus, .minus, .left, .right, .hash, .atSign]

private theorem mem_alphabet (s : Symbol) : s ∈ alphabet := by
  cases s <;> simp [alphabet]

private def checkWord (bound : Int) (syms : List Symbol) : Bool :=
  let p := decodeSymbols syms
  p.xMode || checkProgram 32 bound p

/-- Check every extension of `acc` by `n` retained symbols against the output bound. -/
def checkWords (bound : Int) : Nat → List Symbol → Bool
  | 0, acc => checkWord bound acc
  | n + 1, acc => alphabet.all fun s => checkWords bound n (acc ++ [s])

private theorem checkWords_sound {bound : Int} {n : Nat} {acc w : List Symbol}
    (h : checkWords bound n acc = true) (hlen : w.length = n) :
    checkWord bound (acc ++ w) = true := by
  induction w generalizing n acc with
  | nil =>
    simp at hlen
    subst n
    simpa [checkWords] using h
  | cons s w ih =>
    simp only [List.length_cons] at hlen
    subst n
    have hs := List.all_eq_true.mp h s (mem_alphabet s)
    simpa [List.append_assoc] using ih hs rfl

theorem exactWitness_le_of_checkWords {n : Nat} {bound z : Int}
    (h : checkWords bound n [] = true) (hw : ExactWitness n z) : z ≤ bound := by
  obtain ⟨src, hi, hlen, d, ⟨m, hm⟩, hp, hz⟩ := hw
  have hw' := checkWords_sound h hlen
  have hi' : (decode src).xMode = false := by simpa [isIPromo] using hi
  change (decode src).xMode || checkProgram 32 bound (decode src) = true at hw'
  simp only [hi', Bool.false_or] at hw'
  exact checkProgram_sound hw' hi' hm hp hz

theorem checkWords_step {bound : Int} {n : Nat} {acc : List Symbol}
    (h : ∀ s, checkWords bound n (acc ++ [s]) = true) : checkWords bound (n + 1) acc = true :=
  List.all_eq_true.mpr (fun s _ => h s)

end Promo.SmallUpper
