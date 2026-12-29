---
title: Find and prove differences in code with calls
milestone: 5
order: 59
status: done
needs: judge-calls, run-calls
size: medium
touches: Matchmark/Prove/CallDifferent.lean, Matchmark/Prove.lean, Tests/CallDifferent.lean, examples
check: tools/check.sh
---

## Goal

`matchmark compare` answers `different` for code with calls. The answer shows an input, and what each called function
answers, so that the two sides differ.

## Done when

- `matchmark compare` answers `different` for each pair in [the examples](../docs/design/calls.md#examples) that has
  this answer, and all checkers accept the proof.
- The search tries registers, memory and answers of the named functions. It makes the input and the answers simpler as
  long as the two sides still differ, and proves the simplest one that it finds.
- If all differences that it finds perhaps do not count, the answer is `unknown`, and the reason names the call and the
  register or the byte.
- Two pairs from a compiler are in `examples`: one with a call too many, and one in which a variable is read before a
  call instead of after it.

## Notes

`Tests/Calls.lean` shows the form of a proof. `Side.stops_at_call` and `Side.stops_at_exit` follow a run by evaluation,
and `Function.Alike.answers_of_same` shows that made-up answers fit a description.
