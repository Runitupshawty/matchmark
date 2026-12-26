"""Checks of the benchmark tool without a cross compiler or Lean."""
import json
import sys
import unittest

import pairs


class DisassemblyTests(unittest.TestCase):
    def test_reads_instructions_and_return(self):
        text = '  0: 00150513 addi a0,a0,1\n  4: 00008067 jalr zero,0(ra)\n'
        self.assertEqual(pairs.instructions(text, 'f'), ['00150513', '00008067'])

    def test_rejects_relocation(self):
        with self.assertRaisesRegex(ValueError, 'f: relocation'):
            pairs.instructions('  0: R_RISCV_CALL target\n', 'f')

    def test_rejects_branch_and_multiply(self):
        for op in ('beq', 'mul', 'lw'):
            with self.subTest(op=op), self.assertRaisesRegex(ValueError, 'f: unsupported instruction ' + op):
                pairs.instructions(f'  0: 00000033 {op} a0,a1,a2\n', 'f')

    def test_rejects_compressed_and_code_after_return(self):
        with self.assertRaisesRegex(ValueError, 'unsupported instruction'):
            pairs.instructions('  0: 8082 c.jr ra\n  2: 00008067 jalr zero,0(ra)\n', 'f')
        with self.assertRaisesRegex(ValueError, 'instruction after return'):
            pairs.instructions('  0: 00008067 jalr zero,0(ra)\n  4: 00008067 jalr zero,0(ra)\n', 'f')

    def test_rejects_missing_return(self):
        with self.assertRaisesRegex(ValueError, 'missing return'):
            pairs.instructions('  0: 00150513 addi a0,a0,1\n', 'f')


class RunTests(unittest.TestCase):
    pair = {'name': 'one', 'left': ['00008067'], 'right': ['00150513', '00008067'],
            'mayDiffer': ['a1-a7', 't0-t6']}

    def test_passes_exact_claim_and_checks_exit_code(self):
        script = ('import json,sys; c=json.load(open(sys.argv[1])); '
                  'assert c["format"]==1 and c["processor"]=="rv32i" and '
                  'c["left"]==["00008067"] and c["mayDiffer"]==["a1-a7","t0-t6"]; '
                  'print("equivalent")')
        _, answer, _, _ = pairs.ask(self.pair, [sys.executable, '-c', script], 10)
        self.assertEqual(answer, 'equivalent')
        _, answer, _, _ = pairs.ask(self.pair, [sys.executable, '-c', 'print("different")'], 10)
        self.assertEqual(answer, 'error')

    def test_timeout_and_unknown_reason(self):
        _, answer, _, reason = pairs.ask(self.pair, [sys.executable, '-c', 'import time; time.sleep(1)'], .05)
        self.assertEqual(answer, 'timeout')
        self.assertIn('no answer', reason)
        _, answer, _, reason = pairs.ask(self.pair, [sys.executable, '-c',
                                           'import sys; print("unknown\\nnot covered"); sys.exit(2)'], 10)
        self.assertEqual((answer, reason), ('unknown', 'not covered'))

    def test_corpus_has_distinct_pairs_and_at_least_40_functions(self):
        corpus = json.loads(pairs.DATA.read_text())
        self.assertEqual(len(corpus), 100)
        self.assertEqual(len({p['name'] for p in corpus}), 100)
        self.assertGreaterEqual(len({p['function'] for p in corpus}), 40)
        self.assertTrue(all(p['left'] != p['right'] for p in corpus))
        self.assertEqual(len({(tuple(p['left']), tuple(p['right'])) for p in corpus}), 100)


if __name__ == '__main__':
    unittest.main()
