import contextlib
import importlib.util
import io
import json
import shlex
from pathlib import Path
import tempfile
import unittest
from unittest import mock

SPEC = importlib.util.spec_from_file_location('examples_runner', Path(__file__).with_name('examples.py'))
runner = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(runner)


class ExampleRunnerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.patch = mock.patch.object(runner, 'EXAMPLES', self.root)
        self.patch.start()
        self.addCleanup(self.patch.stop)
        p = self.root / 'sample'
        p.mkdir()
        (p / 'claim.json').write_text('{}')
        (p / 'expected.json').write_text(json.dumps({'truth': 'equivalent', 'today': 'unknown', 'description': 'sample', 'evidence': 'test'}))

    def invoke(self, action, code, timeout=1):
        standin = self.root / 'standin.py'
        standin.write_text(code)
        import sys
        args = [action, '--command', '{} {}'.format(shlex.quote(sys.executable), shlex.quote(str(standin))), '--timeout', str(timeout)]
        with mock.patch.object(sys, 'argv', ['examples.py'] + args), contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()) as err:
            result = runner.main()
        return result, out.getvalue(), err.getvalue()

    def test_unknown_and_summary(self):
        result, out, err = self.invoke('check', "print('unknown'); raise SystemExit(2)")
        self.assertEqual(result, 0)
        self.assertIn('1 examples: 0 equivalent, 0 different, 1 unknown; 0 of 1', out)
        self.assertEqual(err, '')

    def test_wrong_verdict_is_loud_and_record_is_atomic(self):
        before = (self.root / 'sample/expected.json').read_text()
        for action in ('check', 'record'):
            result, _, err = self.invoke(action, "print('different'); raise SystemExit(1)")
            self.assertEqual(result, 1)
            self.assertIn('WRONG VERDICT', err)
            self.assertEqual(before, (self.root / 'sample/expected.json').read_text())

    def test_timeout(self):
        result, _, err = self.invoke('check', 'import time\ntime.sleep(10)', 0.1)
        self.assertEqual(result, 1)
        self.assertIn('timeout', err)

    def test_mismatched_exit_code(self):
        result, _, err = self.invoke('check', "print('unknown')")
        self.assertEqual(result, 1)
        self.assertIn('invalid answer', err)

    def test_record_and_check_change(self):
        result, _, err = self.invoke('check', "print('equivalent')")
        self.assertEqual(result, 1)
        self.assertIn('Changed answers', err)
        self.assertEqual(self.invoke('record', "print('equivalent')")[0], 0)
        self.assertEqual(json.loads((self.root / 'sample/expected.json').read_text())['today'], 'equivalent')
        self.assertEqual(self.invoke('check', "print('equivalent')")[0], 0)

    def test_table(self):
        runner.table()
        self.assertIn('| [sample](sample/) | equivalent | unknown | sample |', (self.root / 'README.md').read_text())


if __name__ == '__main__':
    unittest.main()
