---
title: Cover mov and add on Armv6-M high registers, and nop
milestone: 4
order: 160
status: open
needs: arm-model-mistakes
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Matchmark/Prove, Tests, tools, examples, docs
check: tools/check.sh
---

## Goal

Matchmark should cover the Armv6-M instructions that move and add with any register up to r14, the high ones
(r8 and up) among them, and `nop`. The encodings are in the
[instruction table](../docs/design/cortex-m.md#first-instructions) and the
[Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), sections A5.2 and A6.7.

## Done when

- Matchmark covers `mov` and `add` with r0 to r14, and `nop`, in the model, in both searches and in an example.
- The records of objdump and QEMU (`tools/arm_decode_check.py`, `tools/arm_model_check.py`) cover the new
  instructions. For each of them the tests have a claim that must never get `equivalent`, and
  `tools/plant_mistakes.py` has mistakes for them that are all noticed.
- The table of instructions and the numbers in [how the model is checked](../docs/model-check.md) say what is covered.

## Notes

They leave the flags alone. `pc` stays out. A write to `sp` clears its lowest two bits. These instructions can
change `lr`, so `exec_lr` in `Matchmark/Prove/Sat/Arm.lean`, "no instruction changes `lr`", does not hold with
them.
