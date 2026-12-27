import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent


class ClausesTest(unittest.TestCase):
    def test_equivalent_and_different(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            claim = root / 'claim.json'
            out = root / 'out.cnf'
            difference = {'format': 1, 'processor': 'rv32i', 'left': ['00150513', '00008067'],
                          'right': ['00250513', '00008067'], 'mayDiffer': ['t0-t6']}
            for source, expected in [(ROOT / 'examples/absolute/claim.json', 20), (claim, 10)]:
                claim.write_text(json.dumps(difference), encoding='utf-8')
                result = subprocess.run(['lake', 'env', 'lean', '--run', 'tools/clauses.lean', str(source), str(out)],
                                        cwd=ROOT, capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn('c variable ', out.read_text(encoding='utf-8'))
                solver = subprocess.run(['lake', 'env', 'cadical', '-q', str(out)], cwd=ROOT,
                                        capture_output=True, text=True, timeout=60)
                self.assertEqual(solver.returncode, expected, solver.stdout + solver.stderr)

    def test_no_question_writes_nothing(self):
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / 'missing.cnf'
            result = subprocess.run(['lake', 'env', 'lean', '--run', 'tools/clauses.lean',
                                     'examples/unsupported-load/claim.json', str(output)],
                                    cwd=ROOT, capture_output=True, text=True, timeout=120)
            self.assertIn('no solver question', result.stdout)
            self.assertFalse(output.exists())


if __name__ == '__main__':
    unittest.main()
