"""Checks for the independent Arm example interpreter (requires z3-solver)."""
import unittest
import z3
import evidence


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


if __name__ == '__main__':
    unittest.main()
