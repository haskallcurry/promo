import Promo.Syntax
import Promo.Semantics
import Promo.Evaluator

namespace Promo.Fixtures

set_option maxRecDepth 8192

/-!
# Promo v1 Unary Program Fixtures

Compact, pure six-symbol `xPromo` programs for:
- `factorial` (90 symbols): `n ↦ n!` for `n ≥ 0` (`0! = 1`)
- `collatz` (127 symbols): `n ↦` Collatz stopping time to reach `1` (`collatz 0 = 0`, `collatz 1 = 0`)
- `prime` (333 symbols): `n ↦ 1` if `n` is prime else `0` (`n ≥ 0`)

The exact same six-symbol strings are checked in at `fixtures/{factorial,collatz,prime}.promo`.
Every sample evaluation theorem below is kernel-verified via `runSmallStep_sound`
using only standard Lean axioms.
-/

/-- 90-symbol `xPromo` program computing `n ↦ n!` (`n ≥ 0`). -/
def factorialSource : String :=
  "><>+<#>##<+->#@<#@#>##<-<##@>>>#@@<<#+-->+<#@+--<+>##+--#@@+--<+>>+<#@#+-->>>#@#>##<<<<##@"

/-- 127-symbol `xPromo` program computing the Collatz stopping time of `n` (`0, 1 ↦ 0`). -/
def collatzSource : String :=
  "><#>##<+--#@+-+>+<#@@>>>###<#@@#<<#+--<+>##+-->>>>+<#@#>##@<<<<#@@+--<+>>-<+--<+>+--<#@@@<<++++>>>+--<<++++++>>#@@@+--<<+>>#@@#"

/-- 333-symbol `xPromo` program deciding primality (`n ↦ 1` if `n` is prime else `0`). -/
def primeSource : String :=
  "><#+--#@+--##>>>>#@@<<<<++>>++>+<<#@#<##@>>##@>###<<<+-->+<>>>>+<<<<##+--<<<<+>>>>#@@+--<#@@@>>>>>>#@@#<<<<#@#@>>>>#@##<<##@@>>##@<>+<##@#>###@<<<<+<#@#+--##@+--<<<+>>>###+-->>>>+>>+<<<<<<#@@@+--<<<<<<+>>>>>>#@@#+-->>>+>+<<<<#@#@+--<<<<+>>>>#@##+->>>+<<####>>#@@@@<<<->->+<<##@@+-##@>-<+--<<<##@<<##@>>>>>+->>-<<+--<#@@@#>+--<+>#@@@#"

theorem factorial_len : progLen factorialSource = 90 := by decide
theorem collatz_len   : progLen collatzSource = 127 := by decide
theorem prime_len     : progLen primeSource = 333 := by decide

theorem factorial_xMode : (decode factorialSource).xMode = true := by decide
theorem collatz_xMode   : (decode collatzSource).xMode = true := by decide
theorem prime_xMode     : (decode primeSource).xMode = true := by decide

/-- Helper for certifying a fixture evaluation via `runSmallStep_sound`. -/
private theorem certEval {src : String} {inp out : Int} {limit steps : Nat} {finalHead : Int}
    (h : runSmallStep (decode src) inp limit = .halted out steps finalHead) :
    HaltsWith src inp out :=
  runSmallStep_sound h

/-! ## Kernel-verified sample evaluations: `factorial` -/

theorem factorial_0 : HaltsWith factorialSource 0 1 :=
  certEval (limit := 20) (steps := 14) (finalHead := 0) (by decide)

theorem factorial_1 : HaltsWith factorialSource 1 1 :=
  certEval (limit := 100) (steps := 76) (finalHead := 0) (by decide)

theorem factorial_2 : HaltsWith factorialSource 2 2 :=
  certEval (limit := 250) (steps := 201) (finalHead := 0) (by decide)

theorem factorial_3 : HaltsWith factorialSource 3 6 :=
  certEval (limit := 600) (steps := 505) (finalHead := 0) (by decide)

theorem factorial_4 : HaltsWith factorialSource 4 24 :=
  certEval (limit := 1600) (steps := 1566) (finalHead := 0) (by decide)

/-! ## Kernel-verified sample evaluations: `collatz` -/

theorem collatz_0 : HaltsWith collatzSource 0 0 :=
  certEval (limit := 10) (steps := 6) (finalHead := 0) (by decide)

theorem collatz_1 : HaltsWith collatzSource 1 0 :=
  certEval (limit := 10) (steps := 8) (finalHead := 0) (by decide)

theorem collatz_2 : HaltsWith collatzSource 2 1 :=
  certEval (limit := 100) (steps := 77) (finalHead := 0) (by decide)

theorem collatz_3 : HaltsWith collatzSource 3 7 :=
  certEval (limit := 1400) (steps := 1336) (finalHead := 0) (by decide)

theorem collatz_4 : HaltsWith collatzSource 4 2 :=
  certEval (limit := 250) (steps := 194) (finalHead := 0) (by decide)

theorem collatz_5 : HaltsWith collatzSource 5 5 :=
  certEval (limit := 1000) (steps := 970) (finalHead := 0) (by decide)

theorem collatz_6 : HaltsWith collatzSource 6 8 :=
  certEval (limit := 1600) (steps := 1501) (finalHead := 0) (by decide)

/-! ## Kernel-verified sample evaluations: `prime` -/

theorem prime_0 : HaltsWith primeSource 0 0 :=
  certEval (limit := 10) (steps := 3) (finalHead := 0) (by decide)

theorem prime_1 : HaltsWith primeSource 1 0 :=
  certEval (limit := 10) (steps := 5) (finalHead := 0) (by decide)

theorem prime_2 : HaltsWith primeSource 2 1 :=
  certEval (limit := 100) (steps := 54) (finalHead := 0) (by decide)

theorem prime_3 : HaltsWith primeSource 3 1 :=
  certEval (limit := 400) (steps := 357) (finalHead := 0) (by decide)

theorem prime_4 : HaltsWith primeSource 4 0 :=
  certEval (limit := 500) (steps := 445) (finalHead := 0) (by decide)

theorem prime_5 : HaltsWith primeSource 5 1 :=
  certEval (limit := 1500) (steps := 1404) (finalHead := 0) (by decide)

theorem prime_6 : HaltsWith primeSource 6 0 :=
  certEval (limit := 700) (steps := 626) (finalHead := 0) (by decide)

theorem prime_9 : HaltsWith primeSource 9 0 :=
  certEval (limit := 1600) (steps := 1562) (finalHead := 0) (by decide)

end Promo.Fixtures
