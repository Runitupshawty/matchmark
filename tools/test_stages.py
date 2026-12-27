import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

TOOL = Path(__file__).with_name('stages.py')


@unittest.skipIf(sys.platform == 'win32', 'process sampling requires ps')
class StagesTest(unittest.TestCase):
    def test_child_is_reported(self):
        code = "import subprocess,sys; subprocess.run([sys.executable,'-c','import time; time.sleep(1.3)'])"
        result = subprocess.run([sys.executable, str(TOOL), '--seconds', '5', '--', sys.executable, '-c', code],
                                capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('cpu', result.stdout)
        self.assertIn('time.sleep(1.3)', result.stdout)

    def test_timeout_stops_child(self):
        with tempfile.TemporaryDirectory() as folder:
            marker = str(Path(folder) / 'child-survived')
            child = f"import time; time.sleep(1.5); open({marker!r}, 'w').write('alive')"
            code = f"import subprocess,sys; subprocess.run([sys.executable,'-c',{child!r}])"
            result = subprocess.run([sys.executable, str(TOOL), '--seconds', '0.4', '--', sys.executable, '-c', code],
                                    capture_output=True, text=True, timeout=5)
            self.assertEqual(result.returncode, 124, result.stdout + result.stderr)
            self.assertIn('timed out', result.stdout)
            time.sleep(1.6)
            self.assertFalse(Path(marker).exists(), 'child survived the timeout')


if __name__ == '__main__':
    unittest.main()
