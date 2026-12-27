---
title: Prove Arm code equivalent
milestone: 4
order: 70
status: done
needs: arm-claim-file, prove-comparisons, prove-shifts
size: medium
touches: Matchmark/Prove/Sat, Matchmark/Prove/Library.lean, Matchmark/Prove/Equivalent.lean, Tests/Equivalent.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

Turn Arm claims into clauses, so that the [proofs from a SAT
solver](../docs/how-it-works.md#proofs-from-a-sat-solver) work for them. Flags are new: each is one bit of a
row.

## Done when

- `matchmark compare` answers `equivalent` with a certificate for `ands` done twice and once, for a sum with
  its inputs swapped, and for one claim that compares the flags.
- What both processors need (rows, clauses for sums and bits, the comparison at the end) exists once.
- The theorem for Arm uses only the three standard axioms.
- A claim that is false only because of one flag is refuted.

## Notes

The carry flag of `subs` means "no borrow". `lsrs` uses the lowest eight bits of the amount, not five as on
RISC-V: from 33 on the result and the carry are zero.
