"""Runs a program for a limited time. When the time is up, everything it started ends with it."""
import os
import signal
import subprocess
import tempfile


def started_by(pid):
    """The processes that `pid` started, directly or not, as far as their parents still run."""
    listing = subprocess.run(['ps', '-A', '-o', 'pid=', '-o', 'ppid='], check=True,
                             stdout=subprocess.PIPE, encoding='utf-8').stdout
    children = {}
    for line in listing.splitlines():
        child, parent = map(int, line.split())
        children.setdefault(parent, []).append(child)
    found = [pid]
    for parent in found:  # grows while the loop runs
        found.extend(children.get(parent, []))
    return found[1:]


def send(pids, what):
    for pid in pids:
        try:
            os.kill(pid, what)
        except (ProcessLookupError, PermissionError):
            pass  # it has ended already


def stop(process):
    """
    Ends a program and all that it started. Killing its process group is not enough: Matchmark's
    checkers have groups of their own, so that each can be stopped alone.
    """
    if os.name == 'nt':
        taskkill = os.path.join(os.environ['SYSTEMROOT'], 'System32', 'taskkill.exe')
        result = subprocess.run([taskkill, '/T', '/F', '/PID', str(process.pid)],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode and process.poll() is None:
            raise RuntimeError('the program could not be stopped')
    elif os.name == 'posix':
        # first hold everything, so that nothing can start another process unseen
        held = []
        found = [process.pid]
        while found:
            send(found, signal.SIGSTOP)
            held += found
            found = [pid for pid in started_by(process.pid) if pid not in held]
        send(held, signal.SIGKILL)
    process.kill()
    process.wait()


def run(command, seconds):
    """
    Runs `command` and returns what `subprocess.run` would. Raises `subprocess.TimeoutExpired` if it
    takes longer. Its temporary files are gone afterwards, even if it was stopped.
    """
    with tempfile.TemporaryDirectory() as folder, \
            subprocess.Popen(command, env={**os.environ, 'TMPDIR': folder, 'TMP': folder, 'TEMP': folder}, encoding='utf-8',
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
        try:
            out, err = process.communicate(timeout=seconds)
        except BaseException:
            stop(process)
            raise
    return subprocess.CompletedProcess(command, process.returncode, out, err)
