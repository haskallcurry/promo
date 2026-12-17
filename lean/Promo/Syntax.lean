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

/-- Structurally recursive scanner for a single procedure body. -/
private def parseBodyNormal : List Symbol → Body
  | [] => []
  | .plus :: rest => .add 1 :: parseBodyNormal rest
  | .minus :: rest => .add (-1) :: parseBodyNormal rest
  | .right :: rest => .move 1 :: parseBodyNormal rest
  | .left :: rest => .move (-1) :: parseBodyNormal rest
  | .hash :: rest => parseBodyHash 1 rest
  | .atSign :: rest => parseBodyAt 1 rest
where
  parseBodyHash (acc : Nat) : List Symbol → Body
    | .hash :: rest   => parseBodyHash (2 * acc + 1) rest
    | .atSign :: rest => parseBodyHash (2 * acc) rest
    | rest            => .staticCall acc :: parseBodyNormal rest
  parseBodyAt (acc : Nat) : List Symbol → Body
    | .atSign :: rest => parseBodyAt (acc + 1) rest
    | rest            => .dynCall acc :: parseBodyNormal rest

/-- Scan a single procedure body from left to right into instructions. -/
def parseBody (syms : List Symbol) : Body :=
  parseBodyNormal syms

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
