import contextlib
import io
import json
from pathlib import Path
import shlex
import sys
import tempfile
import unittest
from unittest import mock

import examples


class ExamplesTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        patch = mock.patch.object(examples, 'EXAMPLES', self.root)
        patch.start()
        self.addCleanup(patch.stop)
        self.expected = self.root / 'sample/expected.json'
        self.expected.parent.mkdir()
        (self.root / 'sample/claim.json').write_text('{"processor": "rv32i"}', encoding='utf-8')
        self.expected.write_text(json.dumps(
            {'truth': 'equivalent', 'answer': 'unknown', 'description': 'a sample'}), encoding='utf-8')
        (self.root / 'README.md').write_text(examples.table(), encoding='utf-8')

    def run_tool(self, action, code, *options):
        """Runs the tool with a stand-in for Matchmark. Returns the exit code and the output."""
        script = self.root / 'standin.py'
        script.write_text(code, encoding='utf-8')
        command = f'{shlex.quote(sys.executable)} {shlex.quote(str(script))}'
        out = io.StringIO()
        with mock.patch.object(sys, 'argv', ['examples.py', action, '--command', command, *options]), \
                contextlib.redirect_stdout(out):
            return examples.main(), out.getvalue()

    def test_the_recorded_answer(self):
        code, out = self.run_tool('check', "print('unknown'); raise SystemExit(2)")
        self.assertEqual((code, out), (0, '1 examples, 0 settled, 0 failed, 0 changed\n'))

    def test_a_wrong_verdict_fails_and_is_never_recorded(self):
        before = self.expected.read_text(encoding='utf-8')
        for action in ('check', 'record'):
            code, out = self.run_tool(action, "print('different'); raise SystemExit(1)")
            self.assertEqual(code, 1)
            self.assertIn('sample: WRONG VERDICT different, the truth is equivalent', out)
            self.assertEqual(self.expected.read_text(encoding='utf-8'), before)

    def test_a_better_answer_has_to_be_recorded(self):
        code, out = self.run_tool('check', "print('equivalent')")
        self.assertEqual(code, 1)
        self.assertIn('sample: equivalent, the recorded answer is unknown', out)
        self.assertEqual(self.run_tool('record', "print('equivalent')")[0], 0)
        self.assertEqual(self.run_tool('check', "print('equivalent')")[0], 0)
        self.assertIn('| [sample](sample/) | RV32I | equivalent | equivalent | a sample |',
                      (self.root / 'README.md').read_text(encoding='utf-8'))

    def test_arm_halfwords_and_table(self):
        (self.root / 'sample/claim.json').write_text('{"processor": "armv6-m"}', encoding='utf-8')
        self.assertIn('| [sample](sample/) | Armv6-M |', examples.table())
        source = self.root / 'sample/left.s'
        source.write_text('.syntax unified\n.thumb\nadds r0, r0, r1\nbx lr\n', encoding='utf-8')
        def run(command, **kwargs):
            if command[0] == 'arm-none-eabi-objcopy':
                Path(command[-1]).write_bytes(bytes.fromhex('40187047'))
        with mock.patch.object(examples.subprocess, 'run', side_effect=run) as invoke:
            self.assertEqual(examples.build(source.parent, {'source': 'left.s'}, 'armv6-m'),
                             ['1840', '4770'])
        self.assertEqual(invoke.call_args_list[0].args[0][:3],
                         ['arm-none-eabi-as', '-mcpu=cortex-m0', '-mthumb'])

    def test_code_with_calls_is_linked(self):
        claim = {'format': 3, 'processor': 'rv32i', 'left': [{'at': '0x00001000', 'code': ['7f9010ef', '00008067']}],
                 'right': [{'at': '0x00002000', 'code': ['00008067']}],
                 'calls': [{'name': 'g', 'left': '0x00003000', 'right': '0x00004000'}]}
        (self.root / 'sample/claim.json').write_text(json.dumps(claim), encoding='utf-8')
        (self.root / 'sample/build.json').write_text(
            json.dumps({'left': {'source': 'left.c'}, 'right': {'source': 'right.c'}}), encoding='utf-8')
        code = {'-Ttext=0x00001000': bytes.fromhex('ef10907f' '67800000'), '-Ttext=0x00002000': bytes.fromhex('67800000')}
        linked = []
        def run(command, **kwargs):
            if command[0] == 'riscv64-elf-ld':
                linked.append(command)
            if command[0] == 'riscv64-elf-objcopy':
                Path(command[-1]).write_bytes(code[linked[-1][3]])
        with mock.patch.object(examples.subprocess, 'run', side_effect=run), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(examples.rebuild(), 0)
        self.assertIn('0 programs differ', out.getvalue())
        self.assertEqual([command[3:6] for command in linked],
                         [['-Ttext=0x00001000', '-e', '0'], ['-Ttext=0x00002000', '-e', '0']])
        self.assertIn('--defsym=g=0x00003000', linked[0])
        self.assertIn('--defsym=g=0x00004000', linked[1])

    def test_risc_v_code_of_both_sizes(self):
        (self.root / 'sample/claim.json').write_text('{"processor": "rv32imc"}', encoding='utf-8')
        self.assertIn('| [sample](sample/) | RV32IMC |', examples.table())
        # `c.addi a0, 1; addi t1, a0, 1; c.jr ra`
        self.assertEqual(examples.split(bytes.fromhex('0505' '13731500' '8280'), 'rv32ic'),
                         ['0505', '00157313', '8082'])
        # two halfwords of Arm code, of which the first would be the start of a 32-bit RISC-V instruction
        self.assertEqual(examples.split(bytes.fromhex('43187047'), 'armv6-m'), ['1843', '4770'])
        for processor, code in (('rv32i', '1373'), ('rv32ic', '050513'), ('armv6-m', '40')):
            with self.assertRaisesRegex(ValueError, 'incomplete instruction'):
                examples.split(bytes.fromhex(code), processor)

    def test_answers_that_make_no_sense(self):
        for program in ["print('unknown')", "raise SystemExit(0)", "print('error'); raise SystemExit(3)"]:
            code, out = self.run_tool('check', program)
            self.assertEqual(code, 1)
            self.assertIn('sample: exit code ', out)

    def test_no_answer_in_time(self):
        code, out = self.run_tool('check', 'import time; time.sleep(10)', '--limit', '0.2')
        self.assertEqual(code, 1)
        self.assertIn('sample: no answer after 0.2 seconds', out)

    def test_an_example_with_its_own_search_time(self):
        script = self.root / 'standin.py'
        script.write_text("import sys\nprint('unknown' if sys.argv[1:3] == ['--seconds', '30'] else 'equivalent')\n"
                          "raise SystemExit(2 if sys.argv[2] == '30' else 0)\n", encoding='utf-8')
        command = [sys.executable, str(script), '--seconds', '120']
        self.assertEqual(examples.ask(self.expected.parent, command, 60), ('equivalent', ''))
        self.expected.write_text(json.dumps({**examples.read(self.expected), 'seconds': 30}), encoding='utf-8')
        self.assertEqual(examples.ask(self.expected.parent, command, 60), ('unknown', ''))
        self.assertEqual(command[-1], '120')

    def test_a_table_that_is_out_of_date(self):
        (self.root / 'README.md').write_text('old', encoding='utf-8')
        code, out = self.run_tool('check', "print('unknown'); raise SystemExit(2)")
        self.assertEqual(code, 1)
        self.assertIn('examples/README.md is out of date', out)


if __name__ == '__main__':
    unittest.main()
