---
title: Match loops that count half or a quarter of a length
milestone: 3
order: 149
status: done
needs: statements-from-runs
size: small
touches: Matchmark/Prove/Statement.lean, Matchmark/Prove/InStep.lean, Matchmark/Prove/Sat/Values.lean, Tests/InStep.lean, Tests/data/loops-in-step
check: tools/check.sh
---

## Goal

A loop that adds two words in a round can count its rounds: `srli a1, a1, 1` before the loop, and `addi a1, a1, -1` in
it. `matchmark compare` should answer `equivalent` for it against a loop that adds one word in a round.

## Done when

- A connecting statement can say that a register holds a constant times the number of steps, plus the other terms of
  `Linear`.
- The search finds that value from test runs, and both ways to a proof use it.
- The pair above is `equivalent` in `Tests/data/loops-in-step`, with an even length in the claim, and the same pair with
  a length that may be odd is not.

## Notes

`Statement.shift` and `Statement.rounds` in `Matchmark/Prove/Statement.lean` say what the number of steps is. The counter
is that number less the steps done. A `Term` of a `Linear` value can be the register shifted right for that.

The pairs `half-count`, `quarter-count`, `check-half-count` and `half-count-odd` in
[`Tests/data/loops-in-step`](../Tests/data/loops-in-step/README.md) are these loops. The first two have a proof with
tactics, and the third has one from the solver.
