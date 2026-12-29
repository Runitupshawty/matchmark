---
title: Give an answer for each function that differs between two builds
milestone: 5
order: 85
status: done
needs: compare-builds
size: medium
touches: Matchmark/Builds.lean, Matchmark/Cli.lean, Tests/Cli.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

A user can save and check a claim for each changed function in two builds.

## Done when

- `matchmark builds OLD.elf NEW.elf --claims DIR` writes a claim for every changed readable function and
  lists its path and the answer from `matchmark compare`.
- Without `--claims`, the command lists functions without searching or writing claims.
- Each function is answered in order, one at a time, and its line is printed when it is known; a second run
  can use kept proofs.
- Exit code is 1 if any answer is `different`; otherwise 2 for `unknown`, uncovered, unreadable, duplicate
  or one-sided functions, and if the data differs; otherwise 0. So a changed number in a table never gives 0.
- Tests recheck a saved claim, exercise each exit code, and refuse an unwritable claims directory with an
  error; listing-only behavior stays unchanged.

## Notes

Use the same default claims as `matchmark claim`. `Matchmark/Elf.lean` is not trusted, so an answer is about
the saved claim file, which the user can inspect with `matchmark show`. `matchmark compare` keeps its
proofs, which makes a second run fast without further work.

Put the work on whole builds in `Matchmark/Builds.lean`. `Cli.lean` is trusted and needs an independent
reading, so it gets as few lines as possible.
