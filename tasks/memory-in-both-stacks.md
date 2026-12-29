---
title: Say that memory from the caller is in both stacks or in neither
milestone: 5
order: 70
status: open
needs: prove-calls
size: medium
touches: Matchmark/Trusted/Calls.lean, Matchmark/Prove/Calls.lean, Matchmark/Prove/Sat, docs/design/calls.md, Tests/Calls.lean
check: tools/check.sh
---

## Goal

`g(); return *p;` is `equivalent` to itself when the description of `g` does not name `*p`. By the definitions it is not.
Nothing says that `*p` is outside of both stacks: it can be in the stack of the caller on the left and outside of the
stack on the right. Then a call of `g` leaves the byte on the left and can change it on the right. No real program runs
like this on its two sides, and most functions get pointers.

## Done when

- `Function.Alike` says that a byte of a part behind another register than `sp` is in both stacks or in neither.
- `Tests/Calls.lean` proves `equivalent` for `g(); return *p;` with itself, and `different` for `int x = *p; g(); return x;`
  against `g(); return *p;`.
- `Claim.Equivalent.meets` and the theorem that no claim gets both verdicts still hold, and so does every proof in
  `Tests/JudgeCalls.lean`.
- `matchmark compare` answers `equivalent` for `callerLater []` in `Tests/CallEquivalent.lean`, and for a compared function
  with 8 bytes behind `p` that calls a function with only the first 4 of them.

## Notes

- After a call, a byte behind another register that the called function does not name and that no side has stored to is
  still the same on both sides: outside of the stacks the call makes the same change on both sides, and inside it makes
  none. If both sides have stored to it, their bytes are goals at the call, so it is the same afterwards too.
- `Two.after` in `Matchmark/Prove/Sat/CallMemory.lean` drops the tie of such bytes, and `same_calls` in
  `examples/evidence.py` gives each side its own numbers there.
- The change makes `equivalent` true for more pairs, so the new condition has to be one that every real caller meets.
