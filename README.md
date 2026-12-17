# Promo v1

**Promo** (Procedural Model), designed by **qualiascript**, is a six-symbol programming language in which every finite word over `+-<>#@` is a valid program. Unlike Brainfuck, which requires balanced loop brackets, Promo uses conditional procedure calls for repetition and repurposes `+-` as a procedure separator. Empty procedures are valid, and calls to missing procedures are silently skipped. Across both execution modes, all 6ⁿ words of length *n* can be enumerated directly without syntax filtering—leaving halting as the only question.

Busy Beaver and Kolmogorov complexity ask dual questions about the same set of halting, input-free programs (**iPromo**):

- **iBB(*n*)**: the largest integer returned by a halting iPromo program of exact length *n*.
- **Kᵢ(*z*)**: the shortest iPromo length that halts with output *z*.

A single halting length-*n* iPromo program returning *z* simultaneously certifies **iBB(*n*) ≥ *z*** and **Kᵢ(*z*) ≤ *n***.

Programs share an unbounded integer tape across procedure calls and return the integer under the head upon halting.

The [certified records](bounds/README.md) include **iBB(16) ≥ 265,716** and **iBB(17) ≥ 3⁵²**. An 18-symbol program already returns more than a million decimal digits. A 22-symbol program returns at least a tower of twos of height $2^{126}+132$.

- [Language specification and evaluator optimizations](PROMO.md)
- [Constructive proof of Turing completeness](UNIVERSALITY.md)
- [Busy Beaver and Kolmogorov complexity bounds](bounds/README.md)
- [Lean 4 formalization and machine-checked proofs](lean/)

## Running Promo programs

### Python optimizing evaluator

Requires Python 3.10 or later. [promo.py](promo.py) reads Promo source from a file or standard input. The following example doubles 7 and prints 14:

```sh
echo '><#+--#++' | python3 promo.py --input 7
```

Pass `--limit N` to cap optimized instruction dispatches and `--stats` to print the dispatch count. Run the Python test suite with `python3 -m unittest -v`. The register-machine compiler in [register_translation.py](register_translation.py) produces standard six-symbol Promo source for the universality proof.

### Lean 4 formalization, Turing completeness, and verified bounds

The [lean/](lean/) directory provides a self-contained Lean 4 formalization of Promo v1 with no external dependencies, zero `sorry`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **[Promo/Syntax.lean](lean/Promo/Syntax.lean)** — Alphabet filtering, `><` mode detection, `+-` procedure splitting, and static/dynamic call tokenization.
- **[Promo/Semantics.lean](lean/Promo/Semantics.lean)** — Exact small-step operational semantics (`step`, `StepN`, `Steps`, `HaltsWith`, `Diverges`, `IBBGe`, `KiLe`).
- **[Promo/Shortcuts.lean](lean/Promo/Shortcuts.lean)** — Verified algebraic lemmas for repeated moves and adds, linear multiplier procedures, and exponential affine iteration (`iterAffine`).
- **[Promo/Evaluator.lean](lean/Promo/Evaluator.lean)** & **[Main.lean](lean/Main.lean)** — Executable sparse-tape evaluator, its soundness proof (`runSmallStep_sound`), and the `promo-lean` CLI.
- **[Promo/Bounds.lean](lean/Promo/Bounds.lean)** — Exact halting witnesses for every [Busy Beaver lower bound](bounds/busy-beaver.tsv) through length 22, including strict improvements over `6072022` at lengths 15 through 21.
- **[Promo/Towers.lean](lean/Promo/Towers.lean)** and **[Promo/HyperGrowth.lean](lean/Promo/HyperGrowth.lean)** — Symbolic bounds for the largest outputs, including towers of twos of heights 8, 67 and $2^{126}+132$ at lengths 20, 21 and 22.
- **[Promo/Exact.lean](lean/Promo/Exact.lean)** — Exact Busy Beaver values for lengths 0 through 8. The proof pairs a witness at each length with an upper bound on every halting iPromo word of that length.
- **[Promo/Kolmogorov.lean](lean/Promo/Kolmogorov.lean)** — Certified description lengths for all the Busy Beaver witnesses, a balanced-Horner encoder and the uniform bound **Kᵢ(z) ≤ 26 for every integer from 0 to 10,000**.
- **[Promo/RegisterMachine.lean](lean/Promo/RegisterMachine.lean)** — Shepherdson–Sturgis register machines (`RMProg`), the six-symbol compiler (`translate`) matching [register_translation.py](register_translation.py), the signed-integer wrapper (`translateSigned`) over the canonical `ℤ ↔ ℕ` bijection, and halting/divergence equivalences (`translate_halts_iff`, `translate_diverges_iff`, `translateSigned_halts_iff`, `translateSigned_diverges_iff`).
- **[Promo/Partrec.lean](lean/Promo/Partrec.lean)** — Kleene partial recursive functions (`PartrecCode`, `PartrecEval`) compiled to register machines and then six-symbol `xPromo`, proving Turing completeness over both `ℕ` (`promo_turing_complete_nat`) and signed `ℤ` (`promo_turing_complete_int`).
- **[Promo/Fixtures.lean](lean/Promo/Fixtures.lean)** — Kernel-verified sample evaluations for the unary `xPromo` programs in [fixtures/](fixtures/).

Build and run the Lean 4 project:

```sh
cd lean && lake build
echo '><#+--#++' | ./.lake/build/bin/promo-lean --input 7
```

The exhaustive proofs are a separate target. Run `cd lean && LEAN_NUM_THREADS=1 lake build Promo.Exact` from the project root to verify them. Setting one worker limits concurrent memory use during the search.

## Example fixtures

The [fixtures/](fixtures/) directory contains three pure six-symbol unary `xPromo` programs. Each leaves a clean tape (only the output cell nonzero, if any) with the head returned to cell `0`:

- **[fixtures/factorial.promo](fixtures/factorial.promo)** (90 symbols) — computes *n*! for *n* ≥ 0 (`0! = 1`).
- **[fixtures/collatz.promo](fixtures/collatz.promo)** (127 symbols) — computes the Collatz stopping time to reach 1 (`0, 1 ↦ 0`; `27 ↦ 111`).
- **[fixtures/prime.promo](fixtures/prime.promo)** (333 symbols) — returns `1` if *n* is prime and `0` otherwise (*n* ≥ 0).

```sh
python3 promo.py fixtures/factorial.promo --input 6      # 720
python3 promo.py fixtures/collatz.promo --input 27       # 111
python3 promo.py fixtures/prime.promo --input 29         # 1
```

Promo is distributed under the [GNU General Public License](LICENSE).
