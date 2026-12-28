---
title: Cover the Armv6-M shifts by a constant
milestone: 4
order: 110
status: open
needs: arm-model-mistakes
size: small
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

Matchmark should cover the Armv6-M shifts whose amount is part of the instruction. The encodings are in the
[instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Matchmark covers `lsls`, `lsrs` and `asrs` by a constant, with `movs Rd, Rm`, in the model, in both searches
  and in an example.
- The records of objdump and QEMU (`tools/arm_decode_check.py`, `tools/arm_model_check.py`) cover the new
  instructions. For each of them the tests have a claim that must never get `equivalent`, and
  `tools/plant_mistakes.py` has mistakes for them that are all noticed.
- The table of instructions and the numbers in [how the model is checked](../docs/model-check.md) say what is covered.

## Notes

The amount 0 means 32 for `lsrs` and `asrs`. `lsls` by 0 leaves the C flag alone and is also written
`movs Rd, Rm`.
