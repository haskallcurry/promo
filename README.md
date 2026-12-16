# Promo v1

**qualiascript** designed Promo (Procedural Model) so that every finite word over its six symbols would be a valid program. Brainfuck loops require matching brackets. Promo uses procedure calls for repetition, and each `+-` simply starts another procedure. An empty procedure is valid, and a call to a missing procedure is skipped. Across both modes, all 6ⁿ words of length n can go straight into an enumeration. Which ones halt is a separate question.

Busy Beaver and Kolmogorov complexity ask two questions about the same set of halting, input-free programs (iPromo). For a fixed length n, what is the largest integer a program of exactly that length can return? That is iBB(n). For a fixed output z, what is the shortest program that returns it? That length is Kᵢ(z). A single length-n program that halts with output z witnesses both **iBB(n) ≥ z** and **Kᵢ(z) ≤ n**.

A program shares an unbounded integer tape across procedure calls and returns the integer under its head when it halts.

- [Language rules and compiler optimizations](PROMO.md)
- [Constructive proof of Turing completeness](UNIVERSALITY.md)
- [Provisional Busy Beaver and description-length results](bounds/README.md)

## Run a program

Use Python 3.10 or later. The compiler in [promo.py](promo.py) reads a source file or standard input. This program doubles 7 and prints 14.

```sh
echo '><#+--#++' | python3 promo.py --input 7
```

Use `--limit N` to cap optimized instruction dispatches and `--stats` to print their count. Run the tests with `python3 -m unittest -v`. The [register-machine translation](register_translation.py) generates ordinary Promo source for the proof.

## Future work

A future goal is to formalize the v1 execution rules in Lean and use them to prove selected Busy Beaver lower bounds and Kolmogorov complexity upper bounds. One candidate is the [21-character witness](PROMO.md#a-checked-busy-beaver-witness). Certifying its length and output would give machine-checked proofs of both iBB(21) ≥ 2²⁵⁶ − 2 and Kᵢ(2²⁵⁶ − 2) ≤ 21.

Promo is distributed under the [GNU General Public License](LICENSE).
