---
title: Say why a proof checker did not accept a proof
milestone: 5
order: 110
status: open
needs:
size: small
touches: Matchmark/Trusted/Judge.lean, Tests/Judge.lean, docs/trusted-base.md
check: tools/check.sh
---

## Goal

There is a verdict only if every proof checker accepts the proof. If one does not, the reason says only that these
checkers "refuse it". A checker that ran out of memory or time looks the same as one that found a mistake in the proof,
and the user cannot tell whether another try on a larger computer would help.

## Done when

- For each checker that did not accept the proof, the reason has its name and its own message.
- The text says that a checker "did not accept" the proof. It says "did not finish" only if the message of the checker
  says clearly that it stopped before the end.
- A proof that a checker did not accept or did not finish gets no verdict, as before.
- Tests in `Tests/Judge.lean` have reports of both kinds, a checker without a message, and a message with many lines.
- [What you have to trust](../docs/trusted-base.md#the-proof-checkers) says what both texts mean.

## Notes

`read` in `Judge.lean` makes the reason from `kernel_reports`. `message` returns the text of a step, or "no message".

Texts that say clearly that a checker stopped are, for example, `overflowed its stack`, `fuel exhausted` and
`deterministic timeout`. The exit code does not help: lean4lean ends with 1 both when it refuses a proof and when it
reaches one of its own limits on the number of steps.

`Judge.lean` is trusted and needs an independent reading.
