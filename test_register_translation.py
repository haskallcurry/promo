import unittest

from promo import decode, evaluate
from register_translation import translate, translate_signed


class TranslationTests(unittest.TestCase):
    def test_literal_word_and_halt(self):
        word = translate({"s": ("inc", 1, None)}, "s")
        self.assertEqual(word, "><<+<++#>>+-@#+->+<<-->")
        self.assertEqual(evaluate(decode(word), 7, 100).output, 8)
        self.assertEqual(evaluate(decode(translate({}, None)), 27, 100).output, 27)

    def test_conditional_halt_and_backward_edge(self):
        # Transfer R1 to R3, then put twice that many units back in R1.
        rows = {
            "read": ("jnz", 1, "take", "write"),
            "take": ("dec", 1, "save"),
            "save": ("inc", 3, "read"),
            "write": ("jnz", 3, "out", None),
            "out": ("inc", 1, "again"),
            "again": ("inc", 1, "unsave"),
            "unsave": ("dec", 3, "write"),
        }
        code = decode(translate(rows, "read"))
        for n in range(12):
            result = evaluate(code, n, 5000)
            self.assertEqual((result.status, result.output, result.head), ("halted", 2*n, 0))
            self.assertEqual(result.tape.get(-1), 1)
            self.assertEqual(result.tape.get(-2, 0), 0)
            self.assertEqual(result.tape.get(2, 0), 0)

    def test_signed_conversion(self):
        identity = decode(translate_signed({}, None))
        successor = decode(translate_signed({"s": ("inc", 1, None)}, "s"))
        # On signed inputs, successor of the natural code interchanges signs.
        for x in range(-10, 11):
            self.assertEqual(evaluate(identity, x, 100000).output, x)
            expected = -x if x > 0 else 1-x
            self.assertEqual(evaluate(successor, x, 100000).output, expected)

    def test_signed_scratch_is_private(self):
        rows = {"s": ("inc", 8, "test"), "test": ("jnz", 8, None, "s")}
        self.assertEqual(evaluate(decode(translate_signed(rows, "s")), -3, 20000).output, -3)

    def test_partial_function(self):
        rows = {"s": ("jnz", 1, None, "loop"), "loop": ("jump", "loop")}
        for compiler in [translate, translate_signed]:
            word = decode(compiler(rows, "s"))
            self.assertEqual(evaluate(word, 3, 10000).output, 3)
            self.assertEqual(evaluate(word, 0, 1000).status, "pending")
