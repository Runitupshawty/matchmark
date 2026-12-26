---
title: State and judge claims about Arm code
milestone: 4
order: 40
status: done
needs: arm-step
size: medium
touches: Matchmark/Trusted/ArmClaim.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Trusted/Project.lean, Matchmark/Trusted/Judge.lean, Tests/Judge.lean, docs/trusted-base.md
check: tools/check.sh
---

## Goal

Write down what `equivalent` and `different` mean for Armv6-M, and let the judge accept proofs of it. [The
plan](../docs/design/cortex-m.md#a-statement-of-its-own) keeps this next to the RISC-V statement instead of making one
general statement for both.

## Done when

- `Matchmark/Trusted/ArmClaim.lean` has the claim, with conditions on registers and flags, and the two
  verdicts.
- `Challenge` writes the statement for an Arm claim, and the judge accepts a handwritten proof that `ands`
  done twice is the same as done once.
- The judge refuses that proof for another claim: another processor, one condition less, flags compared, or
  another register that may differ.
- RISC-V statements are written exactly as before.

## Notes

Which registers a caller may rely on: r0 and r1 can hold results, r2, r3 and r12 are free to change, and
the flags mean nothing after a call. See the [procedure call
standard](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst).
