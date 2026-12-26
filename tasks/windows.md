---
title: Run on Windows
milestone: 5
order: 90
status: open
needs:
size: medium
touches: Matchmark/Trusted/Project.lean, Matchmark/Prove, Tests, .github/workflows/check.yml, README.md
check: tools/check.sh
---

## Goal

Matchmark runs on Linux and macOS. On Windows the time limits do not work, because they stop a program and
everything it started with tools that Windows does not have. Make it work there too.

## Done when

- `lake test` and `tools/examples.py check` pass on Windows, and GitHub runs them once a week.
- A program that runs out of time is stopped with everything that it started, on all three systems. A test
  checks this.
- Without a way to be sure of that, the answer is an error, never a verdict.

## Notes

`Project.run` in `Matchmark/Trusted/Project.lean` starts every program. `Workshop.try` uses `env`.
