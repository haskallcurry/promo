import Promo

open Promo

/-- Parse CLI arguments and run a Promo v1 program via the small-step evaluator. -/
def main (args : List String) : IO UInt32 := do
  let mut inputVal : Int := 0
  let mut limit : Nat := 1000000
  let mut showStats : Bool := false
  let mut fileArg : Option String := none
  let mut i := 0
  let arr := args.toArray
  while h : i < arr.size do
    let arg := arr[i]
    if arg == "--input" && i + 1 < arr.size then
      match arr[i + 1]!.toInt? with
      | some v => inputVal := v
      | none =>
        IO.eprintln s!"invalid integer for --input: {arr[i + 1]!}"
        return 2
      i := i + 2
    else if arg == "--limit" && i + 1 < arr.size then
      match arr[i + 1]!.toNat? with
      | some v => limit := v
      | none =>
        IO.eprintln s!"invalid natural number for --limit: {arr[i + 1]!}"
        return 2
      i := i + 2
    else if arg == "--stats" then
      showStats := true
      i := i + 1
    else
      fileArg := some arg
      i := i + 1
  let source ← match fileArg with
    | some path => IO.FS.readFile path
    | none => (← IO.getStdin).readToEnd
  let prog := decode source
  match runSmallStep prog inputVal limit with
  | .halted out steps _ =>
    if showStats then
      IO.eprintln s!"{steps} steps"
    IO.println out
    return 0
  | .pending steps _ =>
    if showStats then
      IO.eprintln s!"{steps} steps"
    IO.eprintln "pending"
    return 1
