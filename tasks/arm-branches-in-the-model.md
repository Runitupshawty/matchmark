---
title: Add branches and bx Rm to the Armv6-M model
milestone: 4
order: 200
status: done
needs: arm-branches-and-memory
size: medium
touches: Matchmark/Trusted/Armv6M.lean, Matchmark/Show.lean, Matchmark/Prove/ArmRun.lean, Matchmark/Prove/ArmDifferent.lean, Matchmark/Prove/ArmEquivalent.lean, Tests, tools, docs
check: tools/check.sh
---

## Goal

Arm code with a branch gets no verdict, because the model has no branches. The model should cover `b`, `b<c>` and
`bx Rm`, as [the design](../docs/design/cortex-m.md#branches) describes, and the search for differences should
find differences in code with branches and loops.

## Done when

- `decode` gives `b<c>` for `1101cccciiiiiiii` with `cccc` from `0000` to `1101`, `b` for `11100iiiiiiiiiii`, and
  `bx Rm` for `010001110mmmm000` with `Rm` from r0 to r14. It gives `none` for `cccc` = `1110` and `1111`, for
  `bx pc`, and for `bx` with a low bit set (`4779`). `Tests/ArmDecode.lean` checks each, and the new cases fail
  on the model before the change.
- `step` sends a branch at place `k` to `k + 2 + offset`, and is `none` if that is outside the code or in the second
  half of a 32-bit instruction. `bx Rm` ends the run as `bx lr` does: covered only if bit 0 of `Rm` is one, with
  `Rm` with this bit cleared as the target. `Tests/ArmStep.lean` has a test for each condition with flags for which
  it holds and flags for which it does not, a branch back, a branch to the place just behind
  the list (not covered), and `bx r3` with an odd and an even value.
- The records of objdump (`Tests/data/arm-decode.txt`) cover the new halfwords, and every one of them decodes as
  objdump says or is listed as not covered with the reason.
- QEMU runs each of the 14 conditions with all 16 combinations of flags, both taken and not taken, and `bx Rm` with
  an odd and an even value for r0 to r12 and `sp`, through `tools/arm_model_check.py`. The model agrees with every
  record.
- `tools/plant_mistakes.py` has mistakes that are all noticed: `bhi` and `bls` swapped, `bge` as `N = 0`, the offset
  counted from `k + 1`, the offset not sign extended, and `cccc` = `1110` taken as "always".
- `matchmark compare` finds `different` for a pair with a branch whose sides differ on some inputs, such as a code
  that ends with 1 or 0 depending on whether `bge` or `bgt` was taken, or a maximum with the signed `bge` against one
  with the unsigned `bcs`, and the certificate checks. (A maximum with `bge` against one with `bgt` is the same
  number for every input, because the two only part when both registers are equal.) A loop with a known limit finds
  its difference too. The search for a proof answers `unknown` for code with a branch, and the reason names the
  branch.
- `matchmark show` prints each branch with its target as a place in the code.
- [The design](../docs/design/cortex-m.md) moves the three instructions to the first table as covered, and
  [`docs/design/README.md`](../docs/design/README.md#places-in-the-code) no longer says that the Arm model has no
  branches.

## Notes

The bits and conditions are in [the design](../docs/design/cortex-m.md#branches). The manual is
[DDI 0419](https://developer.arm.com/documentation/ddi0419/latest): sections A6.7.10 (B), A6.7.15 (BX) and table
A6-1 for the conditions. `armRun` in `Matchmark/Prove/ArmRun.lean` already counts steps, so the search for a
difference stops on a loop that does not end; check that its limit is high enough for a loop of 100 rounds.

This task changes `Matchmark/Trusted/` and needs a reading by somebody else.
