namespace Promo

/-- The six retained symbols of Promo v1 (`+`, `-`, `<`, `>`, `#`, `@`). -/
inductive Symbol where
  | plus
  | minus
  | left
  | right
  | hash
  | atSign
  deriving DecidableEq, Repr, BEq

namespace Symbol

def ofChar? : Char → Option Symbol
  | '+' => some .plus
  | '-' => some .minus
  | '<' => some .left
  | '>' => some .right
  | '#' => some .hash
  | '@' => some .atSign
  | _   => none

def toChar : Symbol → Char
  | .plus   => '+'
  | .minus  => '-'
  | .left   => '<'
  | .right  => '>'
  | .hash   => '#'
  | .atSign => '@'

@[simp] theorem ofChar?_toChar (s : Symbol) : ofChar? (toChar s) = some s := by
  cases s <;> rfl

end Symbol

/-- Discard every character outside the six-symbol alphabet. -/
def filterSymbols (src : String) : List Symbol :=
  src.toList.filterMap Symbol.ofChar?

/-- Render a symbol list back to a canonical six-symbol source string. -/
def renderSymbols (syms : List Symbol) : String :=
  String.ofList (syms.map Symbol.toChar)

theorem filterSymbols_renderSymbols (syms : List Symbol) :
    filterSymbols (renderSymbols syms) = syms := by
  unfold filterSymbols renderSymbols
  simp only [String.toList_ofList]
  induction syms with
  | nil => rfl
  | cons s rest ih =>
    simp [ih]

/-- Decoded Promo v1 instructions, including runtime scheduled left moves. -/
inductive Instr where
  | add (delta : Int)
  | move (delta : Int)
  | staticCall (target : Nat)
  | dynCall (offset : Nat)
  | schedMove (offset : Nat)
  deriving DecidableEq, Repr, BEq

abbrev Body := List Instr

/-- Number of retained symbols represented by one decoded instruction. -/
def Instr.sourceCost : Instr → Nat
  | .add _ | .move _ => 1
  | .staticCall target => target.log2 + 1
  | .dynCall offset => offset
  | .schedMove _ => 0

/-- Which instructions can occur in a decoded source body. -/
def Instr.sourceForm : Instr → Prop
  | .add delta | .move delta => delta = 1 ∨ delta = -1
  | .staticCall target => 0 < target
  | .dynCall offset => 0 < offset
  | .schedMove _ => False

/-- Retained length of one body, excluding the procedure separators. -/
def bodySourceCost (body : Body) : Nat :=
  (body.map Instr.sourceCost).sum

def allAdjacent (allowed : α → α → Prop) : List α → Prop
  | [] => True
  | i :: rest => (∀ j, rest.head? = some j → allowed i j) ∧ allAdjacent allowed rest

/-- Constraints on adjacent decoded calls from the parser. -/
def Instr.callAdjacent : Instr → Instr → Prop
  | .staticCall _, .staticCall _
  | .staticCall _, .dynCall _
  | .dynCall _, .dynCall _ => False
  | _, _ => True

/-- Constraints on adjacent decoded instructions from the parser and the `+-` separator. -/
def Instr.sourceAdjacent : Instr → Instr → Prop
  | .staticCall _, .staticCall _
  | .staticCall _, .dynCall _
  | .dynCall _, .dynCall _ => False
  | .add a, .add b => a = 1 → b ≠ -1
  | _, _ => True

theorem Instr.callAdjacent_of_sourceAdjacent {a b : Instr} (h : sourceAdjacent a b) :
    callAdjacent a b := by
  cases a <;> cases b <;> simp [callAdjacent, sourceAdjacent] at *

theorem allAdjacent.imp {rel rel' : α → α → Prop}
    (h : ∀ a b, rel a b → rel' a b) {l : List α} (hl : allAdjacent rel l) :
    allAdjacent rel' l := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    exact ⟨fun b hb => h a b (hl.1 b hb), ih hl.2⟩

/-- A decoded Promo v1 program. -/
structure Program where
  xMode : Bool
  procs : List Body
  deriving DecidableEq, Repr

/-- Split a symbol list at every `+-` separator, left to right.
    The empty word produces `[[]]`; `+-+-` produces `[[], [], []]`. -/
def splitBodies : List Symbol → List (List Symbol)
  | [] => [[]]
  | .plus :: .minus :: rest => [] :: splitBodies rest
  | s :: rest =>
    match splitBodies rest with
    | [] => [[s]]
    | b :: bs => (s :: b) :: bs

theorem splitBodies_ne_nil (syms : List Symbol) : splitBodies syms ≠ [] := by
  fun_induction splitBodies <;> simp_all

/-- The retained source length is the total body length plus two per separator. -/
theorem splitBodies_length_cost (syms : List Symbol) :
    ((splitBodies syms).map List.length).sum + 2 * ((splitBodies syms).length - 1) =
      syms.length := by
  fun_induction splitBodies
  all_goals simp_all [splitBodies_ne_nil]
  case case2 rest _ =>
    have hlen : 0 < (splitBodies rest).length :=
      List.length_pos_iff.mpr (splitBodies_ne_nil rest)
    omega
  all_goals omega

private def Symbol.bodyAdjacent (a b : Symbol) : Prop :=
  a = .plus → b ≠ .minus

private theorem splitBodies_head_minus (syms : List Symbol) :
    ∀ b, (splitBodies syms).head? = some b →
      b.head? = some .minus → syms.head? = some .minus := by
  fun_induction splitBodies <;> simp_all

private theorem splitBodies_bodyAdjacent (syms : List Symbol) :
    ∀ body ∈ splitBodies syms, allAdjacent Symbol.bodyAdjacent body := by
  fun_induction splitBodies
  all_goals simp_all [allAdjacent, splitBodies_ne_nil]
  case case4 s rest b bs hsep hsplit _ =>
    intro j hj hp hm
    subst s j
    have hr := splitBodies_head_minus rest b (by simp [hsplit]) hj
    cases rest with
    | nil => simp at hr
    | cons a t =>
      simp at hr
      subst a
      exact hsep t rfl rfl

/-- Scanner state for single-pass structural parsing of a procedure body. -/
inductive ParseMode where
  | normal
  | inHash (acc : Nat)
  | inAt (acc : Nat)

/-- Structurally recursive scanner for a single procedure body. -/
def parseBodyGo : ParseMode → List Symbol → Body
  | .normal, [] => []
  | .inHash acc, [] => [.staticCall acc]
  | .inAt acc, [] => [.dynCall acc]
  | .normal, .plus :: rest => .add 1 :: parseBodyGo .normal rest
  | .normal, .minus :: rest => .add (-1) :: parseBodyGo .normal rest
  | .normal, .right :: rest => .move 1 :: parseBodyGo .normal rest
  | .normal, .left :: rest => .move (-1) :: parseBodyGo .normal rest
  | .normal, .hash :: rest => parseBodyGo (.inHash 1) rest
  | .normal, .atSign :: rest => parseBodyGo (.inAt 1) rest
  | .inHash acc, .hash :: rest => parseBodyGo (.inHash (2 * acc + 1)) rest
  | .inHash acc, .atSign :: rest => parseBodyGo (.inHash (2 * acc)) rest
  | .inHash acc, .plus :: rest => .staticCall acc :: .add 1 :: parseBodyGo .normal rest
  | .inHash acc, .minus :: rest => .staticCall acc :: .add (-1) :: parseBodyGo .normal rest
  | .inHash acc, .right :: rest => .staticCall acc :: .move 1 :: parseBodyGo .normal rest
  | .inHash acc, .left :: rest => .staticCall acc :: .move (-1) :: parseBodyGo .normal rest
  | .inAt acc, .atSign :: rest => parseBodyGo (.inAt (acc + 1)) rest
  | .inAt acc, .plus :: rest => .dynCall acc :: .add 1 :: parseBodyGo .normal rest
  | .inAt acc, .minus :: rest => .dynCall acc :: .add (-1) :: parseBodyGo .normal rest
  | .inAt acc, .right :: rest => .dynCall acc :: .move 1 :: parseBodyGo .normal rest
  | .inAt acc, .left :: rest => .dynCall acc :: .move (-1) :: parseBodyGo .normal rest
  | .inAt acc, .hash :: rest => .dynCall acc :: parseBodyGo (.inHash 1) rest

/-- Scan a single procedure body from left to right into instructions. -/
def parseBody (syms : List Symbol) : Body :=
  parseBodyGo .normal syms

private def ParseMode.sourceCost : ParseMode → Nat
  | .normal => 0
  | .inHash acc => acc.log2 + 1
  | .inAt acc => acc

private theorem log2_double_add_one {n : Nat} (hn : 0 < n) :
    (2 * n + 1).log2 = n.log2 + 1 := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [Nat.log2_def (2 * n + 1), ite_eq_left (by omega), hdiv]

private def ParseMode.valid : ParseMode → Prop
  | .normal => True
  | .inHash acc | .inAt acc => 0 < acc

private theorem parseBodyGo_length (mode : ParseMode) (syms : List Symbol)
    (hmode : mode.valid) :
    bodySourceCost (parseBodyGo mode syms) = mode.sourceCost + syms.length := by
  fun_induction parseBodyGo
  all_goals
    simp_all [bodySourceCost, Instr.sourceCost, ParseMode.sourceCost, ParseMode.valid,
      log2_double_add_one]
  case case11 acc _ =>
    rw [Nat.log2_two_mul (by omega)]
    omega
  all_goals omega

theorem parseBody_sourceCost (syms : List Symbol) :
    bodySourceCost (parseBody syms) = syms.length := by
  simpa [parseBody, ParseMode.sourceCost] using parseBodyGo_length .normal syms trivial

private theorem parseBodyGo_form (mode : ParseMode) (syms : List Symbol)
    (hmode : mode.valid) :
    ∀ i ∈ parseBodyGo mode syms, i.sourceForm := by
  fun_induction parseBodyGo
  all_goals
    simp_all [Instr.sourceForm, ParseMode.valid]

theorem parseBody_sourceForm (syms : List Symbol) :
    ∀ i ∈ parseBody syms, i.sourceForm :=
  parseBodyGo_form .normal syms trivial

private theorem parseBodyGo_head_static (acc : Nat) (syms : List Symbol) :
    ∃ k, (parseBodyGo (.inHash acc) syms).head? = some (.staticCall k) := by
  induction syms generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons s rest ih =>
    cases s <;> first | exact ⟨acc, rfl⟩ | exact ih _

private theorem parseBodyGo_head_dynamic (acc : Nat) (syms : List Symbol) :
    ∃ n, (parseBodyGo (.inAt acc) syms).head? = some (.dynCall n) := by
  induction syms generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons s rest ih =>
    cases s <;> first | exact ⟨acc, rfl⟩ | exact ih _

private theorem parseBodyGo_head_sub (mode : ParseMode) (syms : List Symbol) :
    (parseBodyGo mode syms).head? = some (.add (-1)) → syms.head? = some .minus := by
  fun_induction parseBodyGo
  all_goals simp_all
  all_goals
    intro h
    first
    | rw [(parseBodyGo_head_static _ _).choose_spec] at h
      nomatch h
    | rw [(parseBodyGo_head_dynamic _ _).choose_spec] at h
      nomatch h

private theorem parseBodyGo_adjacent (mode : ParseMode) (syms : List Symbol)
    (hs : allAdjacent Symbol.bodyAdjacent syms) :
    allAdjacent Instr.sourceAdjacent (parseBodyGo mode syms) := by
  fun_induction parseBodyGo
  all_goals
    simp_all [allAdjacent, Instr.sourceAdjacent, Symbol.bodyAdjacent]
  case case21 acc rest _ =>
    intro j hj
    rw [(parseBodyGo_head_static _ _).choose_spec] at hj
    cases hj
    trivial
  all_goals
    intro j hj
    cases j <;> simp
    all_goals
      intro h
      subst h
      exact hs.1 .minus (parseBodyGo_head_sub .normal _ hj) rfl

@[simp] theorem parseBody_nil : parseBody [] = [] := rfl
@[simp] theorem parseBody_plus (rest : List Symbol) :
    parseBody (.plus :: rest) = .add 1 :: parseBody rest := rfl
@[simp] theorem parseBody_minus (rest : List Symbol) :
    parseBody (.minus :: rest) = .add (-1) :: parseBody rest := rfl
@[simp] theorem parseBody_right (rest : List Symbol) :
    parseBody (.right :: rest) = .move 1 :: parseBody rest := rfl
@[simp] theorem parseBody_left (rest : List Symbol) :
    parseBody (.left :: rest) = .move (-1) :: parseBody rest := rfl

/-- Mode selection: `xPromo` iff the first two retained symbols are `><`. -/
def isXMode : List Symbol → Bool
  | .right :: .left :: _ => true
  | _ => false

/-- Decode a retained symbol list into a Promo v1 program. -/
def decodeSymbols (syms : List Symbol) : Program :=
  { xMode := isXMode syms
    procs := (splitBodies syms).map parseBody }

theorem decodeSymbols_procs_ne_nil (syms : List Symbol) : (decodeSymbols syms).procs ≠ [] := by
  simp [decodeSymbols, splitBodies_ne_nil]

theorem decodeSymbols_length_cost (syms : List Symbol) :
    ((decodeSymbols syms).procs.map bodySourceCost).sum +
        2 * ((decodeSymbols syms).procs.length - 1) = syms.length := by
  simpa [decodeSymbols, List.map_map, Function.comp_def, parseBody_sourceCost] using
    splitBodies_length_cost syms

theorem decodeSymbols_sourceForm (syms : List Symbol) :
    ∀ body ∈ (decodeSymbols syms).procs, ∀ i ∈ body, i.sourceForm := by
  intro body hbody
  obtain ⟨symbols, _, rfl⟩ := List.mem_map.mp hbody
  exact parseBody_sourceForm symbols

theorem decodeSymbols_sourceAdjacent (syms : List Symbol) :
    ∀ body ∈ (decodeSymbols syms).procs, allAdjacent Instr.sourceAdjacent body := by
  intro body hbody
  obtain ⟨symbols, hsymbols, rfl⟩ := List.mem_map.mp hbody
  exact parseBodyGo_adjacent .normal symbols (splitBodies_bodyAdjacent syms symbols hsymbols)

/-- Decode an arbitrary source string into a Promo v1 program. -/
def decode (src : String) : Program :=
  decodeSymbols (filterSymbols src)

/-- Program length: number of retained symbols in the source. -/
def progLen (src : String) : Nat :=
  (filterSymbols src).length

/-- Predicate for input-free (iPromo) mode. -/
def isIPromo (src : String) : Bool :=
  !(decode src).xMode

end Promo
