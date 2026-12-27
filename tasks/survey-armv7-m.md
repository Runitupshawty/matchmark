---
title: Survey Armv7-M
milestone: 6
order: 20
status: open
needs:
size: small
touches: docs/research
check: tools/check.sh links tasks
---

## Goal

Armv7-M, the instruction set of the Cortex-M3 and M4, is [the next
processor](../docs/roadmap.md#6-a-frame-for-every-processor). Find out what there is to build on, so that the
model can start with the instructions that matter most.

## Done when

- `docs/research/armv7-m.md` answers the questions in [how to survey a
  processor](../docs/research/survey-a-processor.md).
- It says which of the instructions that GCC uses are already in the
  [plan for Armv6-M](../docs/design/cortex-m.md), which are new 16-bit ones, and which have 32 bits.
- It says where the Cortex-M4 has more than the Cortex-M3, and whether code compiled for one of them runs on the
  other.

## Notes

The manual is the [Armv7-M Architecture Reference
Manual](https://developer.arm.com/documentation/ddi0403/latest). QEMU 11.2.0 has machines for both, among them
`mps2-an385` (Cortex-M3) and `mps2-an386` (Cortex-M4). Look closely at `it`, which makes the next instructions
depend on a condition.

People find this task through [issue 72](https://github.com/Runitupshawty/matchmark/issues/72). Write `Closes #72`
in the pull request.
