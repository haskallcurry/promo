# Promo

**Promo** (Procedural Model), designed by **qualiascript**, is a six-symbol programming language in which every finite word over `+-<>#@` is a valid program. Unlike Brainfuck, which requires balanced loop brackets, Promo uses conditional procedure calls for repetition and repurposes `+-` as a procedure separator. Empty procedures are valid, and calls to missing procedures are silently skipped. Across both execution modes, all 6ⁿ words of length *n* can be enumerated directly without syntax filtering—leaving halting as the only question.

Busy Beaver and Kolmogorov complexity ask dual questions about the same set of halting, input-free programs (**iPromo**):

- **iBB(*n*)**: the largest integer returned by a halting iPromo program of exact length *n*.
- **Kᵢ(*z*)**: the shortest iPromo length that halts with output *z*.

A single halting length-*n* iPromo program returning *z* simultaneously certifies **iBB(*n*) ≥ *z*** and **Kᵢ(*z*) ≤ *n***.

Programs share an unbounded integer tape across procedure calls and return the integer under the head upon halting.

Lean proves **iBB(*n*) = *n*** for lengths 0 through 9 and **iBB(10) = 11**. The [certified lower bounds](bounds/README.md) include **iBB(15) ≥ 268,435,428**. A 16-symbol program produces more than $10^{17}$ decimal digits. A 17-symbol program reaches at least a tower of twos of height 28. At every length from 19 onward there is a witness reaching height $2^{256}+2$ or more.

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

The [lean/](lean/) directory provides a self-contained Lean 4 formalization of Promo with no external dependencies, zero `sorry`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **[Promo/Syntax.lean](lean/Promo/Syntax.lean)** — Alphabet filtering, `><` mode detection, `+-` procedure splitting, and static/dynamic call tokenization.
- **[Promo/Semantics.lean](lean/Promo/Semantics.lean)** — Exact small-step operational semantics (`step`, `StepN`, `Steps`, `HaltsWith`, `Diverges`, `IBBGe`, `KiLe`).
- **[Promo/Shortcuts.lean](lean/Promo/Shortcuts.lean)** — Verified algebraic lemmas for repeated moves and adds, linear multiplier procedures, and exponential affine iteration (`iterAffine`).
- **[Promo/Evaluator.lean](lean/Promo/Evaluator.lean)** & **[Main.lean](lean/Main.lean)** — Executable sparse-tape evaluator, its soundness proof (`runSmallStep_sound`), and the `promo-lean` CLI.
- **[Promo/Bounds.lean](lean/Promo/Bounds.lean)** — Machine-checked exact halting witnesses for all 23 rows (`n = 0..22`) of [bounds/busy-beaver.tsv](bounds/busy-beaver.tsv), built on [SmallRecords.lean](lean/Promo/SmallRecords.lean), [Selector.lean](lean/Promo/Selector.lean), [Cascade.lean](lean/Promo/Cascade.lean), [Towers.lean](lean/Promo/Towers.lean), [Hyper.lean](lean/Promo/Hyper.lean), and [HyperGrowth.lean](lean/Promo/HyperGrowth.lean).
- **[Promo/DriftRecords.lean](lean/Promo/DriftRecords.lean)** and **[Promo/DriftGrowth.lean](lean/Promo/DriftGrowth.lean)** — A family of halting witnesses for every length from 15 onward and lower bounds on their growth.
- **[Promo/NestedRecords.lean](lean/Promo/NestedRecords.lean)** and **[Promo/NestedGrowth.lean](lean/Promo/NestedGrowth.lean)** — Recursion that uses an earlier result as the depth of a second computation. The resulting programs improve the certified table at lengths 17 through 22.
- **[Promo/Towers.lean](lean/Promo/Towers.lean)** and **[Promo/HyperGrowth.lean](lean/Promo/HyperGrowth.lean)** — Earlier constructions using multiplication and exponentiation. [HyperUpper.lean](lean/Promo/HyperUpper.lean) bounds the earlier outputs from above for comparison.
- **[Promo/Exact.lean](lean/Promo/Exact.lean)** — Exact Busy Beaver values for lengths 0 through 10 and exact shortest description lengths for outputs 0 through 13. The proof pairs each witness with an upper bound on all halting programs of the relevant lengths.
- **[Promo/Kolmogorov.lean](lean/Promo/Kolmogorov.lean)** — Machine-checked description-length bounds (`Kᵢ(z) ≤ n`) for all Busy Beaver witnesses, a verified balanced-Horner encoder for all `z ∈ ℕ`, and the uniform bound **`Kᵢ(z) ≤ 25` for every `0 ≤ z ≤ 10,000`**. The table [bounds/kolmogorov.tsv](bounds/kolmogorov.tsv) lists a verified witness for every integer in that range.
- **[Promo/RegisterMachine.lean](lean/Promo/RegisterMachine.lean)** — Shepherdson–Sturgis register machines (`RMProg`), the six-symbol compiler (`translate`) matching [register_translation.py](register_translation.py), the signed-integer wrapper (`translateSigned`) over the canonical `ℤ ↔ ℕ` bijection, and halting/divergence equivalences (`translate_halts_iff`, `translate_diverges_iff`, `translateSigned_halts_iff`, `translateSigned_diverges_iff`).
- **[Promo/Partrec.lean](lean/Promo/Partrec.lean)** — Kleene partial recursive functions (`PartrecCode`, `PartrecEval`) compiled to register machines and then six-symbol `xPromo`, proving Turing completeness over both `ℕ` (`promo_turing_complete_nat`) and signed `ℤ` (`promo_turing_complete_int`).
- **[Promo/Fixtures.lean](lean/Promo/Fixtures.lean)** — Kernel-verified sample evaluations for the unary `xPromo` programs in [fixtures/](fixtures/).

Build and run the Lean 4 project:

```sh
cd lean && lake build
echo '><#+--#++' | ./.lake/build/bin/promo-lean --input 7
```

The [exhaustive proofs](bounds/README.md#proving-an-exact-value) take substantially longer than the default build. To check them separately with a single worker, run `cd lean && LEAN_NUM_THREADS=1 lake build Promo.Exact` from the project root.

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
