---
title: Prove that straight code with calls and memory does the same
milestone: 5
order: 61
status: open
needs: judge-calls, run-calls
size: medium
touches: Matchmark/Prove/CallEquivalent.lean, Matchmark/Prove/Sat, Tests/CallEquivalent.lean, examples
check: tools/check.sh
---

## Goal

`matchmark compare` answers `equivalent` for two versions of a function without branches that make the same calls, also
when a called function or the compared one gets memory. For code in which no function gets memory it does.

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

[How a proof goes](../docs/design/calls.md#how-a-proof-goes) says what is there. `callProblem` gives nothing for a
compared function with `memory`, and `Two.call` nothing for a called one. `look` in
`Matchmark/Prove/CallEquivalent.lean` says so in the reason, and changes with them.

- **Parts in the stack frame.** The address of a part of a called function is a row that is the stack pointer at the
  start plus a constant, on both sides, so its bytes are cells of the frame. Before the call, the bytes of a part that
  is not `fill` are goals. After it, those in a `write` or `fill` part are one new row for both sides, those in a
  `scratch` part are forgotten, and those in a `read` part stay.
- **Parts from the caller.** Up to the first call, a byte of such a part that no side has stored to is the same on both
  sides. So a load from it gives one new row for both sides, and only bytes that one side has stored to need a cell. At a
  call and at the end the cells of both sides are goals. A store leaves the cells behind another register alone only if
  a condition `apart` says so.
- **After a call,** a byte of such a part is known to be the same on both sides only if the called function names it, or
  if it is outside of both stacks. Nothing says that a part behind another register than `sp` is outside of both: its
  address can be above the stack pointer in one stack and outside of the other, and then the call changes the byte on
  one side only. So `g(); return *p;` is not `equivalent` by the definition if `g` does not name `*p`.
- Two parts of a called function that overlap have to overlap in the same way on both sides (`shape` of
  `Function.Alike`).
- `Two.run_between` in `Matchmark/Prove/Sat/CallRun.lean` is about sides that change nothing but their own frame, and has
  to say more once a side stores to memory of the caller.
- `examples/evidence.py` covers only calls in which no function gets memory (`same_calls`).
