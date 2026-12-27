import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

import stages
from test_time_limit import runs

TOOL = Path(__file__).with_name('stages.py')


class ReportTest(unittest.TestCase):
    def looks(self, *names):
        """What is reported about a process that has these names in looks a second apart."""
        seen = {}
        for now, name in enumerate(names):
            stages.note(seen, float(now), {7, 8}, {7: (1, now / 10, name), 9: (1, 0.0, 'somebody else')})
        return stages.report(seen)

    def test_last_command_counts(self):
        self.assertEqual(self.looks('sh -c "exec sleep 3"', 'sleep 3', 'sleep 3'),
                         ['   0.0 ...    2.0     2.0 s  cpu    0.2  sleep 3'])

    def test_ending_process_keeps_its_command(self):
        for ending in ('(sleep)', '[sleep] <defunct>'):
            self.assertEqual(self.looks('sleep 3', ending), ['   0.0 ...    1.0     1.0 s  cpu    0.1  sleep 3'])

    def test_short_process_is_left_out(self):
        self.assertEqual(self.looks('sleep 0.1'), [])


@unittest.skipIf(sys.platform == 'win32', 'process sampling requires ps')
class StagesTest(unittest.TestCase):
    def test_child_is_reported(self):
        # On a busy computer some seconds can pass between two looks. Then a child has to stay longer to be seen twice.
        for length in ('3', '20'):
            code = f"import subprocess; subprocess.run(['/bin/sleep', '{length}'])"
            result = subprocess.run([sys.executable, str(TOOL), '--seconds', '60', '--', sys.executable, '-c', code],
                                    capture_output=True, text=True, timeout=90)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            # the command line of its parent names it too, so only a line of its own counts
            if re.search(rf'(?m) s  cpu +[0-9.]+  /bin/sleep {length}$', result.stdout):
                return
        self.fail(result.stdout)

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
