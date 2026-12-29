---
title: Prove that straight code with calls and memory does the same
milestone: 5
order: 61
status: done
needs: judge-calls, run-calls
size: medium
touches: Matchmark/Prove/CallEquivalent.lean, Matchmark/Prove/Sat, Tests/CallEquivalent.lean, examples
check: tools/check.sh
---

## Goal

`matchmark compare` answers `equivalent` for two versions of a function without branches that make the same calls, also
when a called function or the compared one gets memory.

## Done when

- It answers `equivalent` for pairs from a compiler with a local variable whose address is given away, with an argument
  on the stack, with an argument that the compared function itself gets on the stack, and with memory from the caller
  that both sides load from and store to before and after a call.
- Each of these has a pair that only looks alike and gets no proof: another number in the variable, a load moved to the
  other side of the call, another number on the stack, a `scratch` part read after the call.
- No pair in [the examples](../docs/design/calls.md#examples) with another answer gets a proof.
- The time of all checkers for a function with ten calls that get a local variable is measured and written into the pull
  request.

## Notes

[How a proof goes](../docs/design/calls.md#how-a-proof-goes) says what is there.
