"""Checks for the independent Arm example interpreter (requires z3-solver)."""
import unittest
import subprocess
import sys
from pathlib import Path
import z3
import evidence
import exhaustive


class ArmEvidenceTest(unittest.TestCase):
    def run_arm(self, words, values, flags=(False, False, False, False)):
        regs = [evidence.num(v) for v in values] + [evidence.num(0)] * (14 - len(values)) + [evidence.num(1)]
        out, fs, returns, target = evidence.arm_execute(words + ['4770'], regs, list(map(z3.BoolVal, flags)))
        return ([z3.simplify(v).as_long() for v in out],
                [z3.is_true(z3.simplify(f)) for f in fs], z3.is_true(z3.simplify(returns)))

    def test_subtract_and_move_have_different_carry(self):
        _, subs, _ = self.run_arm(['1a00'], [42])
        _, mov, _ = self.run_arm(['2000'], [42])
        self.assertEqual(subs, [False, True, True, False])
        self.assertEqual(mov, [False, True, False, False])

    def test_constant_sums_and_reverse_subtraction(self):
        cases = [(['1cc8'], [0, 10], 13, [False, False, False, False]),
                 (['1ec8'], [0, 3], 0, [False, True, True, False]),
                 (['30ff'], [0x7fffff80], 0x8000007f, [True, False, False, True]),
                 (['38ff'], [255], 0, [False, True, True, False]),
                 (['4248'], [0, 1], 0xffffffff, [True, False, False, False])]
        for words, inputs, result, flags in cases:
            with self.subTest(words=words):
                regs, actual, returned = self.run_arm(words, inputs)
                self.assertEqual((regs[0], actual, returned), (result, flags, True))

    def test_register_shift_at_and_above_32(self):
        for amount, value, carry in [(0, 0x80000001, True), (32, 0, True), (33, 0, False), (256, 0x80000001, True)]:
            regs, flags, returned = self.run_arm(['40c8'], [0x80000001, amount], (False, False, True, False))
            self.assertEqual((regs[0], flags[2], returned), (value, carry, True))

    def test_unknown_instruction_and_missing_return_are_errors(self):
        for words in (['be00'], ['2000']):
            with self.assertRaises(ValueError):
                evidence.arm_execute(words, [evidence.num(0)] * 15, [z3.BoolVal(False)] * 4)

    def test_even_link_register_cannot_return(self):
        _, _, returned, _ = evidence.arm_execute(['4770'], [evidence.num(0)] * 15, [z3.BoolVal(False)] * 4)
        self.assertTrue(z3.is_false(z3.simplify(returned)))


class RiscVEvidenceTest(unittest.TestCase):
    def value(self, funct3, a, b):
        word = (1 << 25) | (11 << 20) | (10 << 15) | (funct3 << 12) | (10 << 7) | 0x33
        regs = [evidence.num(0)] * 32
        regs[10], regs[11] = evidence.num(a), evidence.num(b)
        exits = evidence.execute([f'{word:08x}', '00008067'], regs)
        return z3.simplify(exits[0][1][10]).as_long()

    def test_multiply_divide(self):
        cases = [(0, 0xffffffff, 2, 0xfffffffe), (1, 0xffffffff, 2, 0xffffffff),
                 (2, 0xffffffff, 0xffffffff, 0xffffffff), (3, 0xffffffff, 0xffffffff, 0xfffffffe),
                 (4, 0xfffffff9, 2, 0xfffffffd), (5, 0xffffffff, 2, 0x7fffffff),
                 (6, 0xfffffff9, 2, 0xffffffff), (7, 0xffffffff, 2, 1)]
        for f, a, b, expected in cases:
            with self.subTest(funct3=f):
                self.assertEqual(self.value(f, a, b), expected)
        for f in (4, 5): self.assertEqual(self.value(f, 0x80000000, 0), 0xffffffff)
        for f in (6, 7): self.assertEqual(self.value(f, 0x80000000, 0), 0x80000000)
        self.assertEqual(self.value(4, 0x80000000, 0xffffffff), 0x80000000)
        self.assertEqual(self.value(6, 0x80000000, 0xffffffff), 0)

    def test_unknown_example_names(self):
        for script in ('evidence.py', 'exhaustive.py'):
            result = subprocess.run([sys.executable, str(Path(__file__).with_name(script)), 'not-an-example'],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('unknown example', result.stderr)

    def test_unknown_bits_are_refused(self):
        for word in ('02000033', '40001013', 'ffffffff'):
            with self.subTest(word=word):
                with self.assertRaisesRegex(ValueError, word):
                    exhaustive.translate([word], 'f')
        with self.assertRaisesRegex(ValueError, '40001013'):
            evidence.execute(['40001013'], [evidence.num(0)] * 32)


if __name__ == '__main__':
    unittest.main()
