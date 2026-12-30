---
title: Prove that the memory of a called function is apart
milestone: 5
order: 72
status: done
needs: prove-calls
size: small
touches: Matchmark/Prove/Sat/CallDemand.lean, Matchmark/Prove/Sat/CallEvent.lean, Matchmark/Prove/CallLook.lean, Tests/CallEquivalent.lean
check: tools/check.sh
---

## Goal

The description of `memcpy` says that its two parts share no byte, with a condition
[`apart`](../docs/claim-file.md#the-keys). A proof about code that calls such a function shows it at the call.

## Done when

- `matchmark compare` answers `equivalent` for a pair from a compiler that calls a function with this condition, with one
  part in the stack frame and one behind a pointer, and with two parts in the stack frame.
- A call with two parts that share a byte gets no proof, and the reason names the condition.

## Notes

`testOf` in `Matchmark/Prove/Sat/CallDemand.lean` gives nothing for `apart`, because the condition is no calculation with
a register. `separate` in `Matchmark/Prove/Sat/Keys.lean` says whether two ranges share a byte, and `separate_holds` that
it is right. The two ranges of the condition are where `Half.key` finds them on each side.
