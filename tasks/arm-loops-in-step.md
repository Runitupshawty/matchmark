---
title: Prove Armv6-M loops without a known limit equivalent
milestone: 4
order: 265
status: open
needs: arm-prove-branches
size: medium
touches: Matchmark/Prove/ArmImage.lean, Matchmark/Prove/ArmEquivalent.lean, Matchmark/Prove/InStep.lean, Tests, examples, docs
check: tools/check.sh
---

## Goal

A proof about Arm code follows a loop [round by round](../docs/how-it-works.md#loops), so a loop whose number of rounds
is in a register gets `unknown`. For RISC-V there are proofs that go through two loops
[in step](../docs/how-it-works.md#loops-in-step). Use them on the [images](arm-image.md) of Arm code.

## Done when

- A new example gets `equivalent`, accepted by all checkers: a loop that adds `r1` to `r0` as often as `r2` says,
  with a check for zero rounds in front of it, against the same loop with its instructions in another order.
- The same pair with a mistake, such as one round too few on one side, gets `different`.
- The proof goes from the images to the Arm claim with `returns_of_image`, as in `Sat/ArmCheck.lean`.
- Every other example keeps its answer.
- [The roadmap](../docs/roadmap.md#4-arm-cortex-m), [the design](../docs/design/cortex-m.md) and
  [how it works](../docs/how-it-works.md#arm-code) say that such loops are proved.

## Notes

The two images of such a pair, given to `compare` as a RISC-V claim, get `unknown`. Three things are in the way:

- The image ends with a word that is no instruction, for branches that lead nowhere. The search in step refuses code
  with a word that it cannot decode, even if no way leads there.
- A branch back is a branch over a jump in the image. The jump runs one time less than the test, so the rounds that
  the search counts at the jump are not the number in the register. One branch instruction, where the distance fits
  into it, solves this and makes the image shorter.
- Two loops with a check in front meet at the test at their end. There the register for the test holds a flag,
  worked out from the counter before. The connecting statement has only facts such as "this register is the start plus
  so much per round" and "these two registers are the same", so nothing says that the flag is one exactly in the last
  round. It needs a fact of the form "this bit says whether the count is at its end", or a meeting place before the
  comparison.
