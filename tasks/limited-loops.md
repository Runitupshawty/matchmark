---
title: Prove claims about loops with a known limit
milestone: 3
order: 70
status: open
needs: prove-branches
size: medium
touches: Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Equivalent.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/roadmap.md, examples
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
where a run may still be. So a limit that is too small never leads to `equivalent`. What stops loops today is
`goesBack` in `Matchmark/Prove/Equivalent.lean`. The limit chosen there is only right for code that goes forward.

The search can find the limit from its test runs: the largest number of steps that it saw, and some more.
The solver then shows whether that was enough.
