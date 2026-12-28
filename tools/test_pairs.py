"""Checks of the benchmark tool without a cross compiler or Lean."""
import contextlib
import io
import json
import shutil
import tempfile
from pathlib import Path
from unittest.mock import patch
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

    def test_branches_jumps_and_multiple_returns(self):
        text = '  0: 00000463 beq zero,zero,8\n  4: 00008067 jalr zero,0(ra)\n  8: 00008067 jalr zero,0(ra)\n'
        self.assertEqual(len(pairs.instructions(text, 'f')), 3)
        with self.assertRaisesRegex(ValueError, 'outside function'):
            pairs.instructions('  0: 00000463 beq zero,zero,8\n  4: 00008067 jalr zero,0(ra)\n', 'f')
        with self.assertRaisesRegex(ValueError, 'unsupported instruction'):
            pairs.instructions('  0: 02050533 mul a0,a0,zero\n', 'f')
        with self.assertRaisesRegex(ValueError, 'unsupported instruction'):
            pairs.instructions('  0: 8082 c.jr ra\n', 'f')

    def test_signature_ignores_registers_order_and_branch_offsets(self):
        self.assertEqual(pairs.signature(['00150513', '00b50663']),
                         pairs.signature(['00d78863', '00178793']))
        self.assertNotEqual(pairs.signature(['00150513']), pairs.signature(['00250513']))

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

    def test_report_separates_branch_results_and_shortens_reasons(self):
        from types import SimpleNamespace
        branch = dict(self.pair, name='branch', left=['00000063', '00008067'])
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'sample.c'
            source.write_text('')
            source.with_suffix('.json').write_text(json.dumps([self.pair, branch]))
            output = Path(tmp) / 'results.md'
            args = SimpleNamespace(names=[], command='unused', only=None, jobs=1,
                                   limit=150, output=str(output))
            answers = [('one', 'equivalent', 1, ''), ('branch', 'unknown', 2, 'x' * 250)]
            with patch.object(pairs, 'sources', return_value=[source]), \
                 patch.object(pairs, 'ask', side_effect=answers):
                self.assertEqual(pairs.run(args), 0)
            report = output.read_text(encoding='utf-8')
            self.assertIn('Without branches or jumps: 1 pairs; 1 settled, 1 within 120 seconds.', report)
            self.assertIn('With branches or jumps: 1 pairs; 0 settled, 0 within 120 seconds.', report)
            self.assertIn('x' * 199 + '…', report)
            self.assertNotIn('x' * 200, report)

    def run_against(self, verdict, *answers):
        """The exit code, the output and the table for a pair with this recorded verdict and these answers in turn."""
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as tmp:
            source, table = Path(tmp) / 'sample.c', Path(tmp) / 'results.md'
            source.write_text('')
            source.with_suffix('.json').write_text(json.dumps([self.pair]))
            table.write_text('| Pair | Verdict | Seconds | Reason |\n|---|---|---:|---|\n'
                             f'| one | {verdict} | 1.00 |  |\n')
            args = SimpleNamespace(names=[], command='unused', only=None, jobs=1, limit=150, output=str(table))
            with patch.object(pairs, 'sources', return_value=[source]), patch.object(pairs, 'RESULTS', table), \
                 patch.object(pairs, 'ask', side_effect=[('one', answer, 1, '') for answer in answers]), \
                 contextlib.redirect_stdout(io.StringIO()) as output:
                return pairs.run(args), output.getvalue(), table.read_text(encoding='utf-8')

    def test_lost_verdict_fails(self):
        for answer in ('unknown', 'different'):
            code, output, _ = self.run_against('equivalent', answer, answer)
            self.assertEqual(code, 1)
            self.assertIn(f'one: {answer}, the recorded verdict is equivalent', output)
            self.assertIn('1 recorded verdicts lost', output)

    def test_verdict_that_only_a_busy_computer_missed_is_not_lost(self):
        code, output, table = self.run_against('equivalent', 'unknown', 'equivalent')
        self.assertEqual(code, 0)
        self.assertIn('asked again alone: equivalent', output)
        self.assertIn('| one | equivalent |', table)

    def test_timeout_fails_even_if_the_second_try_gives_the_verdict(self):
        self.assertEqual(self.run_against('equivalent', 'timeout', 'equivalent')[0], 1)

    def test_pair_without_a_recorded_verdict_can_get_any_answer(self):
        for answer in ('unknown', 'equivalent'):
            self.assertEqual(self.run_against('unknown', answer)[0], 0)

    def test_recorded_table_has_a_verdict_for_every_settled_pair(self):
        settled = int(pairs.RESULTS.read_text(encoding='utf-8').split('\n\n')[1].split()[0])
        self.assertEqual(len(pairs.recorded()), settled)

    def test_collection_has_distinct_pairs_and_enough_branch_free_functions(self):
        corpus = [p for source in pairs.sources(None)
                  for p in json.loads(source.with_suffix('.json').read_text())]
        branch_free = [p for p in corpus if not pairs.has_branch(p)]
        self.assertGreaterEqual(len(branch_free), 100)
        self.assertGreaterEqual(len({p['function'] for p in branch_free}), 60)
        self.assertEqual(len({p['name'] for p in corpus}), len(corpus))
        self.assertTrue(all(p['left'] != p['right'] for p in corpus))
        self.assertEqual(len({(tuple(p['left']), tuple(p['right'])) for p in corpus}), len(corpus))



class CorpusTests(unittest.TestCase):
    def test_distinct_ways_in_all_corpora(self):
        for source in pairs.sources(None):
            corpus = json.loads(source.with_suffix('.json').read_text())
            for pair in corpus:
                if len(pair.get('ways', [])) == 2 and pair['ways'][0] != pair['ways'][1]:
                    self.assertNotEqual(pairs.signature(pair['left']), pairs.signature(pair['right']), pair['name'])

    @unittest.skipUnless(shutil.which('cc'), 'cc is not available')
    def test_ways_agree_and_bad_way_fails(self):
        pairs.try_sources()
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'bad.c'
            source.write_text('typedef unsigned int u32;\nu32 f__a(u32 x) {return x;}\nu32 f__b(u32 x) {return x+1;}\n')
            with patch.object(pairs, 'DIR', Path(tmp)):
                with self.assertRaises(Exception):
                    pairs.try_sources(['bad'])


if __name__ == '__main__':
    unittest.main()
