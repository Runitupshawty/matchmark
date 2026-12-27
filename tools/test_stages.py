import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

from test_time_limit import runs

TOOL = Path(__file__).with_name('stages.py')


@unittest.skipIf(sys.platform == 'win32', 'process sampling requires ps')
class StagesTest(unittest.TestCase):
    def test_child_is_reported(self):
        code = "import subprocess; subprocess.run(['/bin/sleep','3'])"
        result = subprocess.run([sys.executable, str(TOOL), '--seconds', '12', '--', sys.executable, '-c', code],
                                capture_output=True, text=True, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        # the command line of its parent names it too, so only a line of its own counts
        self.assertRegex(result.stdout, r'(?m) s  cpu +[0-9.]+  /bin/sleep 3$')

    def test_timeout_stops_child(self):
        with tempfile.TemporaryDirectory() as folder:
            number = Path(folder) / 'child'
            code = ("import subprocess, sys; child = subprocess.Popen(['/bin/sleep', '100']); "
                    "open(sys.argv[1], 'w').write(str(child.pid)); child.wait()")
            result = subprocess.run([sys.executable, str(TOOL), '--seconds', '3', '--',
                                     sys.executable, '-c', code, str(number)],
                                    capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 124, result.stdout + result.stderr)
            self.assertIn('timed out', result.stdout)
            child = int(number.read_text())
            deadline = time.monotonic() + 20
            while runs(child) and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertFalse(runs(child), 'the child goes on after the time is up')


if __name__ == '__main__':
    unittest.main()
