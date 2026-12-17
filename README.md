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

### Lean 4 implementation and machine-checked bounds

The [lean/](lean/) directory contains a self-contained Lean 4 formalization of Promo v1 (no external dependencies):

- [Promo/Syntax.lean](lean/Promo/Syntax.lean) — six-symbol alphabet filter, mode selection (`><`), `+-` procedure splitting, and binary/dynamic call tokenization.
- [Promo/Semantics.lean](lean/Promo/Semantics.lean) — exact small-step operational semantics (`step`, `StepN`, `Steps`, `HaltsWith`, `Diverges`, `IBBGe`, `KiLe`).
- [Promo/Shortcuts.lean](lean/Promo/Shortcuts.lean) — verified algebraic execution lemmas for repeated moves/adds, linear multiplier procedures, and exponential affine iteration (`iterAffine`).
- [Promo/Evaluator.lean](lean/Promo/Evaluator.lean) & [Main.lean](lean/Main.lean) — executable sparse-tape evaluator and `promo-lean` CLI.
- [Promo/Bounds.lean](lean/Promo/Bounds.lean) — kernel-verified proofs of **all 22 Busy Beaver lower bounds** (`n = 0..21`) in [bounds/busy-beaver.tsv](bounds/busy-beaver.tsv), including `iBB(21) ≥ 2²⁵⁶ − 2` and 7 strictly improved bounds (`n = 10, 11, 15, 16, 17, 18, 19`) via the self-calling `>+<@>…` pattern (e.g., `iBB(10) ≥ 11`, `iBB(19) ≥ 81,905`).
- [Promo/Kolmogorov.lean](lean/Promo/Kolmogorov.lean) — kernel-verified Kolmogorov complexity upper bounds (`Kᵢ(z) ≤ n`), including all 22 Busy Beaver witnesses (`Kᵢ(11) ≤ 10`, `Kᵢ(273) ≤ 15`, `Kᵢ(1092) ≤ 16`, `Kᵢ(3255) ≤ 17`, `Kᵢ(2²⁵⁶ − 2) ≤ 21`), a verified universal balanced-Horner encoder using `<>` as a zero-digit separator, and a machine-checked proof of **`Kᵢ(z) ≤ 26` for every `0 ≤ z ≤ 10,000`** (strictly improving 2,399 rows in [bounds/kolmogorov.tsv](bounds/kolmogorov.tsv)).

Build and run the Lean 4 project with:

```sh
cd lean && lake build
echo '><#+--#++' | ./.lake/build/bin/promo-lean --input 7
```

## Future work

A remaining formalization goal is to mechanize the constructive [Turing completeness proof](UNIVERSALITY.md) (register-machine translation and partial-recursive universality) in Lean 4 on top of `Promo/Semantics.lean`.

Promo is distributed under the [GNU General Public License](LICENSE).
