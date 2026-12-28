---
title: Prove claims about code that loads and stores whole words
milestone: 3
order: 120
status: done
needs: memory-in-claim-files, prove-branches, unused-memory, conditions-about-addresses, sums-with-one-base
size: medium
touches: Matchmark/Prove/Memory.lean, Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Step.lean, Matchmark/Prove/Sat/Place.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Plan.lean, Matchmark/Prove/Library.lean, Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Input.lean, Matchmark/Prove/Different.lean, Tests/Cells.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/claim-file.md, docs/design/beyond-straight-line.md, examples
check: tools/check.sh
---

## Goal

Code that loads and stores whole words should get `equivalent` when both sides do the same, also when it uses a
stack frame. [The design](../docs/design/beyond-straight-line.md#proofs-for-code-with-memory) looks at memory in
cells of four bytes, and a place has a row for each cell as it has one for each register.

This task covers `lw` and `sw` at a register's first value plus a constant. If the code stores anything, all its cells
start from the same register.

## Done when

- A function that saves registers on the stack and the same function without it are `equivalent`, with the
  stack as scratch memory. An example shows it.
- Two stores to `a0` and `a0 + 4` in the other order are `equivalent`.
- A loop that sets ten words to zero forward and one that does it backward are `equivalent`, and so are a loop
  that adds up ten words by index and one that moves a pointer.
- Tests have a pair for each of these, and none of them is `equivalent`: another number is stored, the stack is not
  scratch memory, an access is not inside its part, a store goes to a part that may only be read, no condition says
  that the address is a multiple of 4.
- Whether two addresses with the same register and different constants are equal is decided without the
  solver.
- The theorem that connects the check with `Claim.Equivalent` uses only the three standard axioms.
- For all other loads and stores the answer is `unknown`, and the reason names the instruction and says what is
  not covered.

## Notes

The search's plan names the cells, as it names the number of steps. The plan is not trusted: the search can follow
the code with the cells it knows, and start again with one more when it comes to an address that is not among
them.

Sums of the same numbers in another order are [a task of their own](sums-in-any-order.md).

`Rows.of` works with more than 32 rows, and so does `chooseAll_holds`. In `Check.lean` the number 32 stands for "all
registers" in `start`, `toCompare` and `compare`. The Arm check uses the last two as well and has no cells.
