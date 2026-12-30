---
title: Name the conditions that contradict each other
milestone: 5
order: 66
status: done
needs: conditions-about-addresses
size: small
touches: Matchmark/Prove/Input.lean, Matchmark/Prove/Obstacle.lean, Matchmark/Prove/ArmDifferent.lean, Tests, docs/claim-file.md
check: tools/check.sh
---

## Goal

If no input meets the conditions of a claim, the answer is `unknown` with the reason "no input meets the conditions". In
a claim with ten conditions the user has to find out by hand which of them do not go together. The reason should name
them.

## Done when

- For conditions on one register that contradict each other, the reason names them in the words of `matchmark show`, for
  example `no input meets the conditions a0 = 0x00000010 and a0 below 0x00000008 (unsigned)`.
- It names no condition that is not needed for the contradiction: without any one of those that it names, the others
  can be met.
- It works for `equals`, `below` and `multipleOf`, for conditions on single bits and flags in Arm claims, and for one
  condition that can never be met, such as `below` 0.
- If the search finds no input but it is not certain that there is none, the text does not speak of a contradiction.
- `docs/claim-file.md` says that the reason names the conditions that contradict each other.

## Notes

`Input.meeting` looks for an input that meets the conditions, and `obstacle` in `Matchmark/Prove/Obstacle.lean` writes
the reason.

For Arm, `meeting` and `obstacle` are in `Matchmark/Prove/ArmDifferent.lean`. There, `meeting` also asks for an odd
`lr`, which a return needs, and the reason is "no input with an odd `lr` meets the conditions". Conditions that only
leave an even `lr` do not contradict each other, so this text stays for them.

Conditions on different registers cannot contradict each other, except with `apart`, which is about two parts of
memory. So each register can be looked at alone. To make the list short, take out one condition after the other as long
as the rest still contradicts itself.
