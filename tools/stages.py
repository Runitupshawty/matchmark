#!/usr/bin/env python3
"""Run a command and report its longer-lived processes."""
import argparse
import os
import subprocess
import sys
import tempfile
import time

import time_limit


def cpu_seconds(value):
    parts = value.split(':')
    seconds = 0.0
    for part in parts:
        seconds = seconds * 60 + float(part)
    return seconds


def sample():
    result = subprocess.run(['ps', '-A', '-o', 'pid=', '-o', 'ppid=', '-o', 'time=', '-o', 'command='],
                            check=True, stdout=subprocess.PIPE, text=True)
    rows = {}
    for line in result.stdout.splitlines():
        fields = line.split(None, 3)
        if len(fields) == 4:
            try:
                rows[int(fields[0])] = (int(fields[1]), cpu_seconds(fields[2]), fields[3])
            except ValueError:
                continue
    return rows


def run(command, seconds):
    start = time.monotonic()
    seen = {}
    with tempfile.TemporaryFile(mode='w+', encoding='utf-8') as output:
        process = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT)
        try:
            while process.poll() is None:
                now = time.monotonic() - start
                rows = sample()
                descendants = set(time_limit.started_by(process.pid)) | {process.pid}
                for pid in descendants:
                    if pid in rows:
                        _, cpu, name = rows[pid]
                        first = seen.get(pid, (now, now, 0, name))[0]
                        seen[pid] = (first, now, cpu, name)
                if now >= seconds:
                    time_limit.stop(process)
                    print(f'whole: {now:.1f} s, timed out')
                    code = 124
                    break
                time.sleep(0.1)
            else:
                code = process.returncode
                print(f'whole: {time.monotonic() - start:.1f} s, exit {code}')
            for first, last, cpu, name in sorted(seen.values()):
                if last - first >= 0.8:
                    print(f'{first:6.1f} ... {last:6.1f}  {last-first:6.1f} s  cpu {cpu:6.1f}  {name}')
            output.seek(0)
            print(output.read(), end='')
            return code
        finally:
            if process.poll() is None:
                time_limit.stop(process)


def main():
    if os.name == 'nt':
        print('stages is not available on Windows')
        return 1
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seconds', type=float, default=120)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command and command[0] == '--':
        command = command[1:]
    if not command or args.seconds <= 0:
        parser.error('supply a command and a positive time limit')
    return run(command, args.seconds)


if __name__ == '__main__':
    sys.exit(main())
