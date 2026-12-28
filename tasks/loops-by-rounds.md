---
title: Prove claims about loops that go back from several places
milestone: 3
order: 127
status: done
needs: bytes-in-memory
size: small
touches: Matchmark/Prove/Sat/Turns.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Turns.lean, docs/design/beyond-straight-line.md, examples
check: tools/check.sh
---

## Goal

A loop can go back to its start from several places: with a `continue`, or because the compiler has put a part of an
`if` behind the end of the loop. Code with such a loop should get `equivalent` when both sides do the same, as code
with one way back does. For that, [all ways through a
round](../docs/design/beyond-straight-line.md#proofs-for-code-with-branches) have to meet at the start of the loop
before the next round begins.

## Done when

- The largest of the bytes in a buffer, compiled with `-O1` and with `-O2`, is `equivalent`. An example shows it.
- For each piece of code in a test, an instruction comes before those that it leads to, except at the start of a loop,
  and each loop is in one piece. The test makes up the code.
- Code whose loops have one way back each keeps its proofs, and they take the same time.
- A proof is right with any order. A test follows code in made-up orders and compares the result with the model.

## Notes

Where two ways through a loop meet, a register that is in different rows gets a new one. If one way is a round ahead,
the counter and the address are such registers, and the search no longer knows them. So it cannot say which byte a
load reads, and it cannot tell the last round.

`Turns.lean` works out the order from the branches and jumps alone. The plan of a side has it as a list of numbers,
one for each instruction. Nothing about the list has to be proved.
