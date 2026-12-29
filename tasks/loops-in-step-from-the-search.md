---
title: Prove two loops in step from the search
milestone: 3
order: 141
status: open
needs: loops-without-a-limit
size: medium
touches: Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Loops.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Loops.lean, examples, docs/how-it-works.md
check: tools/check.sh
---

## Goal

`matchmark compare` should answer `equivalent` for two loops that add up a buffer in step, one with a counter and one
with a moving pointer, with a proof that the judge accepts. This is the first slice of
[loops without a known limit](../docs/design/beyond-straight-line.md#loops-without-a-known-limit): the search writes
the proof that `Tests/Loops.lean` has by hand.

## Done when

- `examples/loops-in-step` has the claim of `inStep` in `Tests/Loops.lean` as a claim file, and
  `matchmark compare` on it prints `equivalent`. The judge accepts the proof it writes, and `tools/check.sh examples`
  checks it.
- The same example with `sub` in place of `add` on one side is not `equivalent`, and the answer names an input.
- The search finds the start of each loop, takes the connecting statement from the registers at those starts in test
  runs (equations across the sides, and registers that are their value at the start plus a constant times the
  counter), and writes the start, round and finish lemmas and the verdict.
- The pull request says how long the search and the judge take.

## Notes

The round, start and finish lemmas can be proved with the step lemmas of `Matchmark/Prove/Loops.lean`, `simp` and
`bv_omega`, as in `Tests/Loops.lean`. [rounds-from-the-solver](rounds-from-the-solver.md) moves them to the SAT
solver. Only loops whose rounds go one to one, with one start each and no loop inside, are covered here.

`bv_omega` timed out in the kernel on `(x + 0xffffffff#32).toNat = n` after `simp`. Proving the fact about the
number first, with `bv_omega` on the hypotheses, and rewriting with it afterwards, avoids that.
