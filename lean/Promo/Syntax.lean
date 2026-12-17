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

/-- Scanner state for single-pass structural parsing of a procedure body. -/
private inductive ParseMode where
  | normal
  | inHash (acc : Nat)
  | inAt (acc : Nat)

/-- Structurally recursive scanner for a single procedure body. -/
private def parseBodyGo : ParseMode → List Symbol → Body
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
