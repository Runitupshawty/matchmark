---
title: Add Arm high-register arithmetic
milestone: 4
order: 160
status: open
needs: arm-model-mistakes
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

Add Arm high-register arithmetic. See the [instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Matchmark covers `mov` and `add` with r0 to r14, and `nop`, in the model, in both searches and in an example.
- The records of objdump and QEMU (`tools/arm_decode_check.py`, `tools/arm_model_check.py`) cover the new
  instructions. For each of them the tests have a claim that must never get `equivalent`, and
  `tools/plant_mistakes.py` has mistakes for them that are all noticed.
- The table of instructions and the numbers in [how the model is checked](../docs/model-check.md) say what is covered.

## Notes

They leave the flags alone. `pc` stays out. A write to `sp` clears its lowest two bits. `lr` can change now, so
`exec_lr` in `Matchmark/Prove/Sat/Arm.lean`, "no instruction changes `lr`", is no longer true.
