---
title: Look things up faster in the proofs
milestone: 3
order: 68
status: done
needs: known-numbers
size: small
touches: Matchmark/Prove/Sat, Matchmark/Prove/Library.lean, Tests/Step.lean, Tests/Place.lean, Tests/Paths.lean, Tests/Equivalent.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

For every instruction the search asks whether the same was calculated before, and it goes through a list of all
earlier results to find out. It does the same for known numbers, for decisions, for the next instruction in the
code and for the rows of the registers. Lean's kernel repeats all of this when it checks a proof, so its time
grows with the square of the number of steps: 8 rounds of a CRC take it a quarter of a second, 64 rounds take 12
seconds, and with 200 rounds it gives up. Keep these things where they are found by a number.

## Done when

- A CRC of one register with 200 rounds in a loop, against 1,003 instructions without one, gets through Lean's
  kernel in less than a minute.
- Every claim in `examples/` and `benchmarks/` gets exactly the same clauses as before.
- The theorem in `Check.lean` uses only the three standard axioms.

## Notes

The kernel remembers what a term comes to only for the term that it was asked for, not for those in between. A
number that is only handed on many times turns into a long chain, and everybody who reads it goes along all of
it. A `match` on the number works it out once.

The proofs do not have to know in which list a thing is. They only need that nothing comes out that was not
put in. Where every number stands for one thing, such as the row of a register, they need the exact answer.
