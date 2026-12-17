# Promo v1

**qualiascript** designed Promo (Procedural Model) so that every finite word over its six symbols would be a valid program. Brainfuck loops require matching brackets. Promo uses procedure calls for repetition, and each `+-` simply starts another procedure. An empty procedure is valid, and a call to a missing procedure is skipped. Across both modes, all 6ⁿ words of length n can go straight into an enumeration. Which ones halt is a separate question.

Busy Beaver and Kolmogorov complexity ask two questions about the same set of halting, input-free programs (iPromo). For a fixed length n, what is the largest integer a program of exactly that length can return? That is iBB(n). For a fixed output z, what is the shortest program that returns it? That length is Kᵢ(z). A single length-n program that halts with output z witnesses both **iBB(n) ≥ z** and **Kᵢ(z) ≤ n**.

A program shares an unbounded integer tape across procedure calls and returns the integer under its head when it halts.

- [Language rules and compiler optimizations](PROMO.md)
- [Constructive proof of Turing completeness](UNIVERSALITY.md)
- [Busy Beaver and description-length bounds](bounds/README.md)
- [Lean 4 formalization and machine-checked proofs](lean/)

## Run a program

### Python compiler and fast evaluator

Use Python 3.10 or later. The compiler in [promo.py](promo.py) reads a source file or standard input. This program doubles 7 and prints 14.

```sh
echo '><#+--#++' | python3 promo.py --input 7
```

Use `--limit N` to cap optimized instruction dispatches and `--stats` to print their count. Run the tests with `python3 -m unittest -v`. The [register-machine translation](register_translation.py) generates ordinary Promo source for the universality proof.

### Lean 4 implementation, Turing completeness, and machine-checked bounds

The [lean/](lean/) directory contains a self-contained Lean 4 formalization of Promo v1 (no external dependencies, zero `sorry`, standard Lean axioms only):

- [Promo/Syntax.lean](lean/Promo/Syntax.lean) — six-symbol alphabet filter, mode selection (`><`), `+-` procedure splitting, and binary/dynamic call tokenization.
- [Promo/Semantics.lean](lean/Promo/Semantics.lean) — exact small-step operational semantics (`step`, `StepN`, `Steps`, `HaltsWith`, `Diverges`, `IBBGe`, `KiLe`).
- [Promo/Shortcuts.lean](lean/Promo/Shortcuts.lean) — verified algebraic execution lemmas for repeated moves/adds, linear multiplier procedures, and exponential affine iteration (`iterAffine`).
- [Promo/Evaluator.lean](lean/Promo/Evaluator.lean) & [Main.lean](lean/Main.lean) — executable sparse-tape evaluator, soundness theorem (`runSmallStep_sound`), and `promo-lean` CLI.
- [Promo/Bounds.lean](lean/Promo/Bounds.lean) — kernel-verified proofs of **all 22 Busy Beaver lower bounds** (`n = 0..21`) in [bounds/busy-beaver.tsv](bounds/busy-beaver.tsv), including `iBB(21) ≥ 2²⁵⁶ − 2` and 7 strictly improved bounds (`n = 10, 11, 15, 16, 17, 18, 19`) via the self-calling `>+<@>…` pattern (e.g., `iBB(10) ≥ 11`, `iBB(19) ≥ 81,905`).
- [Promo/Kolmogorov.lean](lean/Promo/Kolmogorov.lean) — kernel-verified Kolmogorov complexity upper bounds (`Kᵢ(z) ≤ n`), including all 22 Busy Beaver witnesses (`Kᵢ(11) ≤ 10`, `Kᵢ(273) ≤ 15`, `Kᵢ(1092) ≤ 16`, `Kᵢ(3255) ≤ 17`, `Kᵢ(2²⁵⁶ − 2) ≤ 21`), a verified universal balanced-Horner encoder using `<>` as a zero-digit separator, and a machine-checked proof of **`Kᵢ(z) ≤ 26` for every `0 ≤ z ≤ 10,000`** (strictly improving 2,399 rows in [bounds/kolmogorov.tsv](bounds/kolmogorov.tsv)).
- [Promo/RegisterMachine.lean](lean/Promo/RegisterMachine.lean) — Shepherdson–Sturgis register machines (`RMProg`), the constructive six-symbol compiler (`translate`) matching [register_translation.py](register_translation.py), the signed-integer wrapper (`translateSigned`) over the canonical `ℤ ↔ ℕ` bijection, and exact halting/divergence equivalence proofs (`translate_halts_iff`, `translate_diverges_iff`, `translateSigned_halts_iff`, `translateSigned_diverges_iff`).
- [Promo/Partrec.lean](lean/Promo/Partrec.lean) — Kleene partial recursive functions (`PartrecCode`, `PartrecEval`) compiled to register machines and then to six-symbol `xPromo`, proving Turing completeness on both `ℕ` (`promo_turing_complete_nat`) and signed `ℤ` (`promo_turing_complete_int`).
- [Promo/Fixtures.lean](lean/Promo/Fixtures.lean) — kernel-verified sample evaluations for the unary `xPromo` fixtures in [fixtures/](fixtures/).

Build and run the Lean 4 project with:

```sh
cd lean && lake build
echo '><#+--#++' | ./.lake/build/bin/promo-lean --input 7
```

## Example fixtures

The [fixtures/](fixtures/) directory includes three pure six-symbol unary `xPromo` programs (all leaving a clean tape with the head back at cell `0`):

- [fixtures/factorial.promo](fixtures/factorial.promo) (90 symbols) — computes `n!` for `n ≥ 0` (`0! = 1`).
- [fixtures/collatz.promo](fixtures/collatz.promo) (127 symbols) — computes the Collatz stopping time to reach `1` (`0, 1 ↦ 0`; `27 ↦ 111`).
- [fixtures/prime.promo](fixtures/prime.promo) (333 symbols) — returns `1` if `n` is prime and `0` otherwise (`n ≥ 0`).

```sh
python3 promo.py fixtures/factorial.promo --input 6      # 720
python3 promo.py fixtures/collatz.promo --input 27       # 111
python3 promo.py fixtures/prime.promo --input 29         # 1
```

Promo is distributed under the [GNU General Public License](LICENSE).
