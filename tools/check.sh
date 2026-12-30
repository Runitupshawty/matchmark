#!/usr/bin/env bash
# Builds everything and runs every check. GitHub runs the same checks on every change.
#
#   tools/check.sh                  all checks
#   tools/check.sh tests examples   only these
#   tools/check.sh tests-1-of-4     only the first of the four parts of `tests`
#
# Needs Lean (installed with elan) and python3.
set -u
cd "$(dirname "$0")/.."

all='tests examples audit kernel tools links tasks readings skills'
[ $# -gt 0 ] || set -- $all
for name in "$@"; do
  if [[ " $all " != *" $name "* && $name != tests-[0-9]-of-[0-9] ]]; then
    echo "there is no check '$name', only: $all"
    exit 1
  fi
done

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

# start NAME   runs the check with this name
start() {
  case $1 in
    tests) check tests lake test ;;
    tests-*) check "$1" lake test -- --part "${1:6:1}/${1:11:1}" ;;
    examples) check examples python3 tools/examples.py check ;;
    audit) check audit lake env lean --run tools/audit.lean Matchmark ;;
    kernel) check kernel lake env leanchecker Matchmark ;;
    tools) check tools python3 -m unittest discover -s tools ;;
    links) check links python3 tools/links.py ;;
    tasks) check tasks python3 tools/tasks.py check ;;
    skills) check skills python3 tools/skills.py ;;
    readings) check readings python3 tools/readings.py ${PULL_REQUEST_HEAD:-} ;;
  esac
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
# `leanchecker` reads every build file it finds, so those of a source file that is gone have to go too
find .lake/build/lib/lean/Matchmark -type f | while read -r file; do
  source=${file#.lake/build/lib/lean/}
  [ -e "${source%%.*}.lean" ] || rm "$file"
done
for name in "$@"; do
  start "$name" &
  # one after the other on a small computer
  [ "$(getconf _NPROCESSORS_ONLN)" -ge 8 ] || wait
done
wait
report "$@"
echo 'all checks passed'
