---
title: Cover mov and add on Armv6-M high registers, and nop
milestone: 4
order: 160
status: done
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
- The search tries no `sp` that is not a multiple of four, because no processor holds one. If two pieces of code
  differ only for such values, the answer is `unknown` and names the two missing conditions: bits 0 and 1 of `sp`
  are 0. [The page about claim files](../docs/claim-file.md#armv6-m-claims) describes them beside the one for `lr`.
- The table of instructions and the numbers in [how the model is checked](../docs/model-check.md) say what is covered.

## Notes

They leave the flags alone. `pc` stays out. A write to `sp` clears its lowest two bits. These instructions can
change `lr`, so `exec_lr` in `Matchmark/Prove/Sat/Arm.lean`, "no instruction changes `lr`", does not hold with
them.

A claim allows every value of `sp` at the start, but a processor holds only multiples of four there. So `mov r0, sp`,
`movs r1, #3` and `ands r0, r1` always leave 0 in r0 on a processor. In a claim they do so only with the two
conditions.

`tools/arm_model_check.py` gives r8 to r12 and `lr` the same values in every run, never sets `sp`, and records
these registers only after the instruction. For these instructions they have to vary, and the record needs them
before and after. `sp` always holds a multiple of four, so the values that the instructions write to it have to
include others. QEMU [clears the lowest two bits of `sp`][sp] too.

[sp]: https://github.com/qemu/qemu/blob/90f510207ed9b3dbef2ac81bd89fcbe0e8b07093/target/arm/tcg/translate.c#L321-L324
