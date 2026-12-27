---
title: Shorten proofs of identical Arm code
milestone: 4
order: 75
status: open
needs: arm-equivalent
size: medium
touches: Matchmark/Prove/ArmEquivalent.lean, Tests/ArmEquivalent.lean
check: tools/check.sh
---

## Goal

Make a proof of identical Arm code cheaper to find and check. The search described in
[how it works](../docs/how-it-works.md#proofs-from-a-sat-solver) can reach its deadline even when
both sides have the same instructions and the solver has found no difference.

## Done when

- A test covers identical Arm code with flags and a short search deadline, and gets an equivalence
  proof that the kernel accepts.
- The test also covers an input where the code cannot return and does not get an equivalence verdict.
- The change records the time used and does not weaken the proof or the conditions on a verdict.

## Notes

A generated claim with `4013 40d9 40d1 4770` on both sides, an odd `lr`, and compared flags returned
`unknown` with a two-second limit. It proved equivalent with a 30-second limit. The short deadline
and other work on the computer can affect timings.
