---
title: Cover the rest of Armv6-M arithmetic
milestone: 4
order: 90
status: done
needs: arm-against-qemu, arm-examples
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Prove/Sat, Tests, tools/arm_model_check.py, docs/design/cortex-m.md, docs/roadmap.md, tasks
check: tools/check.sh
---

## Goal

Go through the 16-bit instructions of Armv6-M that only calculate, and add those that are missing. Then the
arithmetic examples of RISC-V can exist for Arm too, which ends
[milestone 4](../docs/roadmap.md#4-arm-cortex-m).

## Done when

- The plan has a table of these instructions with their state: covered, or in which task.
- There is one new task for each group, such as sums with carry, shifts by a constant, comparisons, copies to
  and from high registers, extending bytes and halfwords, byte order, and multiplication.
- The first group is done in this task, from the model to an example.

## Notes

Compilers for the Cortex-M0 use nearly all of them. Branches and memory follow what milestone 3 does for
RISC-V.
