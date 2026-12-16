import unittest

from promo import decode, evaluate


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
