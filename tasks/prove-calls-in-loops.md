---
title: Prove that branches and loops with calls do the same
milestone: 5
order: 62
status: open
needs: prove-calls
size: medium
touches: Matchmark/Prove/CallEquivalent.lean, Tests/CallEquivalent.lean, examples
check: tools/check.sh
---

## Goal

`matchmark compare` answers `equivalent` for functions that make calls behind a condition or in a loop, such as one that
sends each byte of a buffer.

## Done when

- It answers `equivalent` for pairs from a compiler with a call behind a condition, with a loop of ten calls, and with a
  loop that ends when a called function answers 0 and runs at most ten times.
- A loop whose number of rounds depends only on the answers of a called function gets `unknown`, and the reason names
  the loop.
- The time of all checkers for a loop of ten and of a hundred calls is measured and written into the pull request.

## Notes

A proof about branches follows every path (`Matchmark/Prove/Sat/Paths.lean`). The result of a called function is one
more unknown value on such a path, so a branch on it splits the path like a branch on an argument.
