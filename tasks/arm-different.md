---
title: Find differences in Arm code
milestone: 4
order: 60
status: done
needs: arm-claim-file
size: medium
touches: Matchmark/Prove/Different.lean, Matchmark/Prove/Input.lean, Matchmark/Prove/Workshop.lean, Matchmark/Cli.lean, Tests/Different.lean, Tests/Cli.lean
check: tools/check.sh
---

## Goal

Let the search for a difference work for Armv6-M as well: try many inputs, make the first one that shows a
difference as simple as possible, and prove it.

## Done when

- `matchmark compare` answers `different` with a certificate for two pieces of Arm code that differ in one
  constant, and for two that differ only in a flag that is compared.
- The search itself is written once for both processors. What differs between them is passed to it.
- RISC-V claims are searched as fast as before.

## Notes

The search needs little from a processor: run one input, the numbers in the code, the registers that
matter, and the text of a state for a proof.
