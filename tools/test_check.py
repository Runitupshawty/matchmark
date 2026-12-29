"""Tests that GitHub runs every check in tools/check.sh."""
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parent.parent


class CheckTest(unittest.TestCase):
    def test_github_runs_every_check(self):
        script = (ROOT / 'tools/check.sh').read_text(encoding='utf-8')
        workflow = (ROOT / '.github/workflows/check.yml').read_text(encoding='utf-8')
        every = re.search(r"^all='(.*)'$", script, re.M).group(1).split()
        parts = re.search(r'^ *checks: \[([^]]*)\]$', workflow, re.M).group(1).replace(',', ' ').split()
        tests = [name for name in parts if name.startswith('tests')]
        self.assertEqual(tests, [f'tests-{i + 1}-of-{len(tests)}' for i in range(len(tests))])
        self.assertCountEqual(['tests'] + [name for name in parts if name not in tests], every)


if __name__ == '__main__':
    unittest.main()
