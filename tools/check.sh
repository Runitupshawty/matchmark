#!/usr/bin/env bash
# Builds everything and runs every check. GitHub runs the same script on every change.
#
#   tools/check.sh
#
# Needs Lean (installed with elan) and python3.
set -u
cd "$(dirname "$0")/.."

logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT

# check NAME COMMAND...   runs one check, and keeps its output and how it ended
check() {
  local name=$1 result=ok start=$SECONDS
  shift
  "$@" > "$logs/$name.log" 2>&1 || result=FAILED
  printf '%-7s %s, %d s\n' "$result" "$name" $((SECONDS - start))
  echo "$result" > "$logs/$name.result"
}

# report NAME...   shows the output of the checks that did not succeed, and ends the script
report() {
  local name failed=0
  for name in "$@"; do
    if [ "$(cat "$logs/$name.result" 2> /dev/null)" != ok ]; then
      printf '\n--- %s ---\n' "$name"
      cat "$logs/$name.log"
      failed=1
    fi
  done
  if [ "$failed" = 1 ]; then
    printf '\nsome checks failed\n'
    exit 1
  fi
}

check build lake build --wfail Matchmark matchmark Tests tests
report build

check tests lake test &
check audit lake env lean --run tools/audit.lean Matchmark &
check kernel lake env leanchecker Matchmark &
check tools python3 -m unittest discover -s tools &
check links python3 tools/links.py &
check tasks python3 tools/tasks.py check &
check examples python3 tools/examples.py check &
wait
report tests audit kernel tools links tasks examples
echo 'all checks passed'
