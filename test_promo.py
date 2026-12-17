import csv
import math
from pathlib import Path
import unittest

from promo import decode, evaluate


FIXTURES_DIR = Path(__file__).resolve().parent / "fixtures"
BOUNDS_DIR = Path(__file__).resolve().parent / "bounds"


def run(source, value=0, limit=200):
    return evaluate(decode(source), value, limit)


class PromoTests(unittest.TestCase):
    def test_decoder(self):
        self.assertEqual(decode("+ ignored -+-").procedures, ((), (), ()))
        self.assertEqual(decode("@@ #@#").procedures[0], (("@", 2), ("#", 5)))
        self.assertEqual(decode("><").procedures[0], (("move", 1), ("move", -1)))
        self.assertEqual(run("+" + "#" * 5000).output, 1)
        self.assertEqual(run("><", -(10**200)).output, -(10**200))
        self.assertEqual(run("", 15).output, 0)

    def test_budget_and_dynamic_return(self):
        self.assertEqual(run("", limit=0).status, "halted")
        self.assertEqual(run("+", limit=0).status, "pending")
        self.assertEqual(run("+", limit=1).output, 1)
        with self.assertRaises(ValueError):
            run("", limit=-1)
        self.assertEqual(run("@@", limit=1).head, 0)
        self.assertEqual(run("+>++<@+->+++").output, 2)
        for source, value, output in [("-@-", 0, -2), ("><-", -2, -3), ("#+-", 0, 0)]:
            self.assertEqual(run(source, value).output, output)

    def test_recursive_arithmetic(self):
        for prefix, value in [("--", 3), ("-", -1), ("+", 1), ("", -2), (">+<", 2)]:
            self.assertEqual(run("><#+-" + prefix + "#", value).status, "diverges")
        self.assertEqual(run("><#+---#>+<", 6).tape, {1: 3})
        self.assertEqual(run("><#+-++#--", -6).output, -6)
        self.assertEqual(run("><#+--#++", 0).output, 0)
        for n in range(12):
            self.assertEqual(run("><#+--#+#@+--#@++", n).output, 2**(n+1) - 2)

    def test_dynamic_reentry(self):
        for source, value in [("+<@", 0), ("><--<@", 1), ("<+>+<@+-+<@", 0)]:
            self.assertEqual(run(source, value).status, "diverges")
        result = run("><+<@", -3)
        self.assertEqual((result.output, result.head), (0, -3))

    def test_translated_writes_and_moving_guards(self):
        self.assertEqual(run("+>+>+<<#+->#>").head, 6)
        self.assertEqual(run("+<+<+>>#+-<#<").head, -6)
        self.assertEqual(run("><#+-->+<#>+", 3).tape, {1: 4, 2: 1, 3: 1})
        huge = run("><#+--#>", 10**100, limit=5)
        self.assertEqual((huge.status, huge.head, huge.tape), ("halted", 10**100, {}))

    def test_busy_beaver_witness(self):
        witness = "++#+# +# +--#+#@+--#@++".replace(" ", "")
        self.assertEqual(len(witness), 21)
        self.assertEqual(run(witness, limit=12).output, 2**256 - 2)

    def test_selector_witnesses(self):
        for length, word, output in (
            (15, "#++#+--<@+>#+++", 1092),
            (16, "+#+#+--#+++<+@->", 265716),
        ):
            with self.subTest(length=length):
                self.assertEqual(len(word), length)
                self.assertFalse(decode(word).x_mode)
                self.assertEqual(run(word, limit=410_000).output, output)

    def test_small_drift(self):
        # One trailing plus keeps the leftward recursion small enough to run.
        for k, expected in ((2, 29), (3, 3404)):
            with self.subTest(k=k):
                result = run("#" + "+" * k + "#<+--<@+>#+", limit=20_000)
                self.assertEqual((result.status, result.head, result.output),
                                 ("halted", -k, expected))

    def test_busy_beaver_table(self):
        with (BOUNDS_DIR / "busy-beaver.tsv").open(newline="") as file:
            rows = list(csv.DictReader(file, delimiter="\t"))
        self.assertGreaterEqual(len(rows), 23)
        for n, row in enumerate(rows):
            with self.subTest(length=n):
                word = row["witness"]
                self.assertEqual(int(row["length"]), n)
                self.assertEqual(len(word), n)
                self.assertTrue(set(word) <= set("+-<>#@"))
                self.assertFalse(decode(word).x_mode)
                self.assertTrue(row["credit"])
                if n <= 14:
                    result = run(word, limit=1_000)
                    self.assertEqual(result.output, int(row["reported_output"]))

    def test_positive_entry_of_large_witnesses(self):
        # Enter main on 1 to exercise the base cases. Lean checks the full
        # input-free outputs symbolically.
        with (BOUNDS_DIR / "busy-beaver.tsv").open(newline="") as file:
            rows = list(csv.DictReader(file, delimiter="\t"))
        for n, expected in enumerate((27, 58, 26, 57, 120, 26, 57, 120), start=15):
            with self.subTest(length=n):
                result = run("><" + rows[n]["witness"], value=1, limit=1_000)
                self.assertEqual((result.status, result.head, result.output),
                                 ("halted", -1, expected))

    def test_shortest_descriptions(self):
        lengths = (*range(11), 10, 11, 11)
        with (BOUNDS_DIR / "kolmogorov.tsv").open(newline="") as file:
            rows = csv.DictReader(file, delimiter="\t")
            for value, length in enumerate(lengths):
                with self.subTest(value=value):
                    row = next(rows)
                    self.assertEqual(int(row["integer"]), value)
                    self.assertEqual(int(row["length"]), length)
                    self.assertEqual(len(row["witness"]), length)
                    self.assertFalse(decode(row["witness"]).x_mode)
                    self.assertEqual(run(row["witness"]).output, value)
        # Promo.Kolmogorov.exact_11_twelve uses a second shortest word.
        self.assertEqual(run(">++<@>+++++").output, 12)

    def test_small_cascade(self):
        # With two trailing pluses the length-17 construction is small enough to run.
        self.assertEqual(run(">+<@+@@+--#<#>++", limit=2000).output, 2**9)

    def test_small_hyper_response(self):
        # A single call with (x, y) = (1, 1) gives (g(1), g(2 * g(1))).
        result = run("+>+<#>+-->#<#++<+@->", limit=8000)
        self.assertEqual((result.output, result.tape), (1020, {0: 4, 1: 1020}))

    def test_fixture_factorial(self):
        source = (FIXTURES_DIR / "factorial.promo").read_text(encoding="utf-8").strip()
        prog = decode(source)
        self.assertEqual(len(source), 90)
        self.assertTrue(prog.x_mode)
        for n in range(11):
            result = evaluate(prog, n, 100000)
            expected = math.factorial(n)
            self.assertEqual((result.status, result.output, result.head), ("halted", expected, 0))
            self.assertEqual(result.tape, {0: expected})

    def test_fixture_collatz(self):
        source = (FIXTURES_DIR / "collatz.promo").read_text(encoding="utf-8").strip()
        prog = decode(source)
        self.assertEqual(len(source), 127)
        self.assertTrue(prog.x_mode)
        cases = [(0, 0), (1, 0), (2, 1), (3, 7), (4, 2), (5, 5), (6, 8), (7, 16), (15, 17), (27, 111)]
        for n, expected in cases:
            result = evaluate(prog, n, 2000000)
            self.assertEqual((result.status, result.output, result.head), ("halted", expected, 0))
            self.assertEqual(result.tape, {} if expected == 0 else {0: expected})

    def test_fixture_prime(self):
        source = (FIXTURES_DIR / "prime.promo").read_text(encoding="utf-8").strip()
        prog = decode(source)
        self.assertEqual(len(source), 333)
        self.assertTrue(prog.x_mode)
        primes = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
        for n in range(35):
            result = evaluate(prog, n, 500000)
            expected = 1 if n in primes else 0
            self.assertEqual((result.status, result.output, result.head), ("halted", expected, 0))
            self.assertEqual(result.tape, {} if expected == 0 else {0: 1})
