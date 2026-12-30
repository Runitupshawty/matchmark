from pathlib import Path
import sys
import unittest

try:
    import z3
except ImportError:
    z3 = None
else:
    sys.path.insert(0, str(Path(__file__).parent.parent / 'examples'))
    import evidence

RECORDS = Path(__file__).parent.parent / 'Tests/data/arm-branch.txt'


@unittest.skipUnless(z3, 'needs the Python package z3-solver')
class ArmBranchTest(unittest.TestCase):
    def results(self, words, flags=0):
        """r0 at the end, for the flags N, Z, C and V as the bits 3 to 0, an odd lr and zeros elsewhere."""
        registers = [z3.BitVecVal(0, 32)] * 14 + [z3.BitVecVal(0x101, 32)]
        end, _, returns, target = evidence.arm_execute(
            words, registers, [z3.BoolVal(bool(flags >> bit & 1)) for bit in (3, 2, 1, 0)])
        self.assertTrue(z3.is_true(z3.simplify(returns)))
        self.assertEqual(z3.simplify(target).as_long(), 0x100)
        return z3.simplify(end[0]).as_long()

    def test_conditions_as_recorded_with_qemu(self):
        seen = set()
        for line in RECORDS.read_text(encoding='utf-8').splitlines():
            word, start, _, flags, *rest = map(int, line.split())
            if word >= 0xe000:
                continue
            condition = word >> 8 & 15
            # b<c> over `movs r0, #1` and `bx lr`, to `movs r0, #2` and `bx lr`
            taken = self.results([f'{0xd001 | condition << 8:04x}', '2001', '4770', '2002', '4770'], flags) == 2
            # the offset 255 leads to the next instruction in either case
            if word & 255 != 255:
                self.assertEqual(taken, rest[15] != start + 1, line)
                seen.add((condition, flags))
        self.assertGreater(len(seen), 200)

    def test_branch_without_condition(self):
        self.assertEqual(self.results(['e001', '2001', '4770', '2002', '4770']), 2)

    def test_loop_with_a_fixed_number_of_rounds(self):
        # movs r1, #3; adds r0, r0, #2; subs r1, r1, #1; bne back to the second; bx lr
        self.assertEqual(self.results(['2103', '1c80', '1e49', 'd1fc', '4770']), 6)

    def test_ways_that_are_not_followed(self):
        for word in ('e001', 'd0fc', 'd001'):  # behind the code, before the code, behind the code
            with self.assertRaisesRegex(ValueError, 'a branch out of the code: ' + word):
                self.results([word, '4770', '4770'], 4)
        with self.assertRaisesRegex(ValueError, 'too many branches back: e7fe'):  # to itself
            self.results(['e7fe', '4770'])


if __name__ == '__main__':
    unittest.main()
