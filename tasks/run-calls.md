---
title: Run code with calls on trial inputs
milestone: 5
order: 58
status: done
needs: meaning-of-calls
size: medium
touches: Matchmark/Prove/CallRuns.lean, Tests/CallRuns.lean, Tests/Main.lean
check: lake test
---

## Goal

A trial run of code with calls needs answers for the functions that are only named. It makes them up, gives both sides
the same ones, and compares what the two sides do. The search for differences and the search for proofs start from such
runs.

## Done when

- For a claim with calls, registers and bytes at the start, and answers for the first, second, third call and so on, a
  run gives for each side the list of its calls, each with the registers and bytes that count, and how it ends.
- A made-up answer has values for the result registers, the parts that the function writes to and memory outside of the
  stack. It leaves the protected registers and the stack of the caller as they are, and puts the same numbers on both
  sides into everything else.
- The comparison names the first place where the two sides differ: the number of the call and the register or the byte,
  or the return. A difference that perhaps does not count, such as one in a `mayRead` register, in memory that no
  description names, or in an address in the stack, is told apart from one that counts.
- For each pair in [the examples](../docs/design/calls.md#examples) with the answer `different` there is a test in which
  such a run shows the difference, and for the other pairs the runs show none.
- Runs give the same registers and bytes as `Side.follow` in `Matchmark/Prove/Calls.lean`.

## Notes

The state of the model gets slower with every write to it. `Matchmark/Prove/Fast.lean` has runs with tables for
registers and memory for code without calls, and its parts can be used here. This code is a hint for the search and is
not trusted.
