---
title: Decode the first Arm instructions
milestone: 4
order: 10
status: done
needs:
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Tests/ArmDecode.lean, Tests/Main.lean
check: tools/check.sh
---

## Goal

Start the model of Armv6-M, the instruction set of the Cortex-M0 and M0+: the state of the processor and
the decoding of the six instructions in [the plan](../docs/design/cortex-m.md#first-instructions).

## Done when

- `Matchmark/Trusted/Armv6M.lean` has the registers r0 to r14, the four flags, the instructions as a type,
  and `decode` from a 16-bit halfword.
- Every halfword that is not one of the six encodings gives `none`. A test goes through all 65,536.
- Tests check the fields of each encoding with the registers in every position.

## Notes

[arm-step](arm-step.md) adds `step`. Keep the file as easy to read as `Matchmark/Trusted/RV32.lean`: a
short comment for each instruction with its assembly form, and the section of the manual.

Source: the [Armv6-M Architecture Reference Manual](https://developer.arm.com/documentation/ddi0419/latest).
Do not copy text or pseudocode from it.
