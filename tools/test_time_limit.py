import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

import time_limit

# A program that starts another one in a process group of its own, which starts a third. Each writes
# its number into the folder that it is given, and the first one also the name of a temporary folder.
NESTED = '''
import os, subprocess, sys, tempfile, time
from pathlib import Path
folder, depth = Path(sys.argv[1]), int(sys.argv[2])
if depth == 0:
    (folder / 'temporary').write_text(tempfile.mkdtemp())
if depth < 2:
    subprocess.Popen([sys.executable, __file__, str(folder), str(depth + 1)], start_new_session=(os.name == 'posix'))
(folder / f'{depth}.part').write_text(str(os.getpid()))
(folder / f'{depth}.part').rename(folder / str(depth))
time.sleep(100)
'''


def runs(pid):
    if os.name == 'nt':
        tasklist = Path(os.environ['SYSTEMROOT']) / 'System32' / 'tasklist.exe'
        result = subprocess.run([str(tasklist), '/FI', f'PID eq {pid}', '/FO', 'CSV', '/NH'],
                                check=True, capture_output=True, text=True)
        return f'"{pid}"' in result.stdout
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


class TimeLimitTest(unittest.TestCase):
    def test_what_the_program_did(self):
        done = time_limit.run([sys.executable, '-c', 'import sys; print("out"); print("err", file=sys.stderr); '
                               'sys.exit(3)'], 60)
        self.assertEqual((done.returncode, done.stdout, done.stderr), (3, 'out\n', 'err\n'))

    def test_nothing_goes_on_when_the_time_is_up(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            program = folder / 'nested.py'
            program.write_text(NESTED, encoding='utf-8')
            command = [sys.executable, str(program), str(folder), '0']
            # a busy computer may need longer to start all three
            for seconds in (2, 10, 50):
                with self.assertRaises(subprocess.TimeoutExpired):
                    time_limit.run(command, seconds)
                if (folder / '2').exists():
                    break
            pids = [int((folder / str(depth)).read_text()) for depth in range(3)]
            deadline = time.monotonic() + 20
            while any(map(runs, pids)) and time.monotonic() < deadline:
                time.sleep(0.05)
            left = [pid for pid in pids if runs(pid)]
            if os.name == 'posix':
                time_limit.send(left, signal.SIGKILL)
            else:
                taskkill = Path(os.environ['SYSTEMROOT']) / 'System32' / 'taskkill.exe'
                for pid in left:
                    subprocess.run([str(taskkill), '/T', '/F', '/PID', str(pid)], capture_output=True)
            self.assertEqual(left, [])
            self.assertFalse(Path((folder / 'temporary').read_text()).exists())


if __name__ == '__main__':
    unittest.main()
