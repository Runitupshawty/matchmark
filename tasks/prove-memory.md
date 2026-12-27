---
title: Prove claims about code with memory
milestone: 3
order: 120
status: open
needs: memory-in-claim-files, prove-branches
size: medium
touches: Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Solve.lean, Matchmark/Prove/Library.lean, Matchmark/Prove/Equivalent.lean, Tests/Equivalent.lean, docs/how-it-works.md, examples
check: tools/check.sh
---

## Goal

Turn loads and stores into clauses, so that code with a stack frame can be `equivalent`. [The
design](../docs/design/beyond-straight-line.md#proofs-for-code-with-memory) says how.

## Done when

- A function that saves registers on the stack and the same function without it are `equivalent`, with the
  stack as scratch memory.
- Two stores to different places in the other order are `equivalent`. If the places may be the same, they
  are refuted.
- The theorem that connects the check with `Claim.Equivalent` uses only the three standard axioms.
- Whether two addresses with the same register and different constants are equal is decided without the
  solver.

- Clauses use `multipleOf` and `apart`, and claims with them get past `obstacle`.

## Notes

Start with claims in which every address is a register at the start plus a constant. Addresses that are
calculated, such as in a table, can be a new task.
