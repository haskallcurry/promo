# Promo v1

Promo (Procedural Model), by **qualiascript**, is a six-symbol programming language. Every finite word decodes. A program shares an unbounded integer tape across procedure calls and returns the integer under its head when it halts.

- [Language rules and compiler optimizations](PROMO.md)
- [Constructive proof of Turing completeness](UNIVERSALITY.md)
- [Provisional Busy Beaver and description-length results](bounds/README.md)

## Run a program

Use Python 3.10 or later. The compiler in [promo.py](promo.py) reads a source file or standard input. This program doubles 7 and prints 14.

```sh
echo '><#+--#++' | python3 promo.py --input 7
```

Use `--limit N` to cap optimized instruction dispatches and `--stats` to print their count. Run the tests with `python3 -m unittest -v`. The [register-machine translation](register_translation.py) generates ordinary Promo source for the proof.

Promo is distributed under the [GNU General Public License](LICENSE).
