---
title: Prove that straight code with calls does the same
milestone: 5
order: 61
status: open
needs: judge-calls, run-calls
size: medium
touches: Matchmark/Prove/CallEquivalent.lean, Matchmark/Prove/Sat, Tests/CallEquivalent.lean, examples
check: tools/check.sh
---

## Goal

`matchmark compare` answers `equivalent` for two versions of a function without branches that make the same calls.

## Done when

- It answers `equivalent` for the two versions of `return g(2 * x) + 1;` in `Tests/Calls.lean`, and for pairs from a
  compiler with several calls, with a local variable whose address is given away, with an argument on the stack, and
  with the code of the called function in the claim.
- No pair in [the examples](../docs/design/calls.md#examples) with another answer gets a proof.
- The time of all checkers for a function with ten calls is measured and written into the pull request.

## Notes

A proof goes from call to call. Between two calls both sides are straight code, as in `Matchmark/Prove/Sat/Run.lean`.
After a call the registers that it may change have new unknown values: the same on both sides for a result, and one for
each side for the others. The stack pointers and the return addresses of the two sides are different numbers from the
start. A part of memory that the caller gives is never below the stack pointer, so it is separate from the stack frame.

`Matchmark/Prove/CallCheck.lean` has what a proof of `equivalent` can use too: `Answer.after` is the state after a call
for made-up answers, `Side.Stops.mem` says that code changes no byte outside of its memory regions, and `AnswerCheck`
checks by evaluation that answers fit a description. `Matchmark/Prove.lean` answers `unknown` for a claim with calls
when `proposeCalls` finds no difference; a proof of `equivalent` goes in there before it.
