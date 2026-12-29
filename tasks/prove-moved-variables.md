---
title: Prove that code whose variables moved does the same
milestone: 5
order: 77
status: open
needs: judge-moved-variables, run-moved-variables, prove-calls
size: medium
touches: Matchmark/Prove/CallEquivalent.lean, Matchmark/Prove/Variables.lean, Tests/CallEquivalent.lean, examples
check: tools/check.sh
---

## Goal

`matchmark compare` answers `equivalent` for straight code that reads and writes variables that moved, and the judge
accepts the proof.

## Done when

- It answers `equivalent` for the counter, the two variables that changed places and the address that is returned in a
  register that holds an address, from [the answers](../docs/design/moved-variables.md#answers), and for pairs from a
  compiler with three variables and a call between two writes.
- No pair with another answer gets a proof.
- The time of all checkers for a function that writes ten variables is measured and written into the pull request.

## Notes

The hand proofs in `Tests/Variables.lean` go from instruction to instruction. `SameMemory.read` and
`SameMemory.write` in `Matchmark/Prove/Variables.lean` carry the memories across a load or a store. A load from
`x.left + n` on the left and `x.right + n` on the right is the case `variable` of `SameAddress`, and the proof has to
know `n` and the variable from the claim.
