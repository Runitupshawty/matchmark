---
title: Define call events in Lean for code that calls other functions
milestone: 5
order: 55
status: open
needs: memory-in-claims
size: medium
touches: docs/design/calls.md, docs/design/README.md, docs/roadmap.md, tasks
check: tools/check.sh links tasks
---

## Goal

Nearly every function of a real program calls others. The model covers no calls, so each of these functions
gets `unknown`. A call to a function that the claim only names is an
[event](../docs/design/README.md#events). Write the exact definitions in a design page and in Lean.
[Everyday use](../docs/roadmap.md#5-everyday-use) depends on them. The definitions give calls this meaning:

- If the code of a called function is part of the claim, the run goes through it.
- If the function is only named, the call is an event: the same function, with the same arguments and the same
  memory outside of scratch parts. After it both sides go on with the same unknown values in the registers and
  the memory that the function may change.
- Both sides have to produce the same events in the same order, whatever comes back from each, and end with
  the same results.
- Functions are matched by name, not by address, because the same function is usually at another place in the
  new build. A call into a shared library is such a call.
- The answer lists each named function as a condition: it returns, keeps the registers that the calling
  convention (the rules for how functions use registers) protects, and leaves the caller's scratch memory
  alone.

## Done when

- `docs/design/calls.md` gives the exact definitions for both cases. It says how a claim names a function and
  finds it in each build, what counts as its arguments, what it may change, and how the answer lists the
  conditions.
- The definitions compile in Lean next to the [statement](../Matchmark/Trusted/Claim.lean), without changing
  it.
- They give the expected answer for three small pairs: `equivalent` for the same calls with other calculations
  around them, `different` for two calls in the other order where the first one changes what the second one
  reads, and `different` for a call that is left out.
- New tasks cut the work into pieces for one sitting each.

## Notes

`equivalent` says that both sides return. For a function that is only named, the condition above says that it
returns. A function that never returns, such as `abort`, does not meet it. A function that calls itself is
treated like any other: the run goes through it, or the call is an event.

Others treat calls to the same function as one unknown function with the same result for the same arguments:
[regression verification](https://doi.org/10.1002/stvr.1472) and
[SymDiff](https://github.com/boogie-org/symdiff), both for source code or an intermediate language.
