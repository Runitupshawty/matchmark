---
title: Prove claims about loops with a known limit
milestone: 3
order: 70
status: done
needs: faster-lookups
size: medium
touches: Matchmark/Prove/Sat, Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Search.lean, Tests, docs/how-it-works.md, docs/claim-file.md, docs/trusted-base.md, docs/roadmap.md, examples
check: tools/check.sh
---

## Goal

A loop with a known largest number of rounds can be unrolled: [the
design](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches) says why this needs nothing but a limit on the number of steps.
Choose that limit, and make loops work.

## Done when

- A loop that counts the one bits of a word in 32 rounds and the version without a loop from
  `examples/bit-count` are `equivalent`, or the pull request says how far it gets and what takes the time.
- A CRC-32 of one register, bit by bit in a loop, against the same loop unrolled by hand, is `equivalent`.
- If the limit is too small, the answer is `unknown`, and the reason says that the code may take more
  steps than were looked at.
- A loop that never ends for one input never gets `equivalent`. A test tries it.

## Notes

`Paths.follow` already goes through a loop round by round, and the clause about the results names every place
where a run may still be. So a limit that is too small never leads to `equivalent`.

If every round is done for every input, `Paths.follow` ends by itself in one place behind the code. Measured on a
busy computer: a CRC-32 of one register, with 32 rounds in a loop, ends in the same rows as without a loop. The
solver has nothing to do, and Lean's kernel takes 4 seconds for the clauses of both sides. With 200 rounds, about
1,400 steps of the loop against 1,003 instructions without one, it takes 26 seconds. Counting the one bits of a
word in 32 rounds takes the solver 1 second and 38,834 steps, and Lean's kernel about 80 seconds.

A limit on the steps is only enough if every input does the same number of rounds. Otherwise the loop always has
an open place at its start. That place has the smallest index in the code, so it is always the next one to be
followed, and the code behind the loop never gets its turn. A proof therefore also has to give up a place after
some rounds and to show that no run is there. `Paths.giveUp` does the first. The solver does the second: the
place stays in the clause about the results. How many rounds it takes comes from test runs, and an input that
the solver finds in a place that was given up too early becomes one more test run (`Plan.lean`).
