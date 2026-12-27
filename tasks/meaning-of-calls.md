---
title: Write down what a call to another function means
milestone: 5
order: 55
status: open
needs: memory-in-claims
size: medium
touches: docs/design/calls.md, docs/roadmap.md, tasks
check: tools/check.sh links tasks
---

## Goal

Nearly every function of a real program calls others. The model covers no calls, so today each of these functions
gets `unknown`. Before anybody builds calls, write down what a claim can say about them and what an answer then
means. [Everyday use](../docs/roadmap.md#5-everyday-use) depends on it.

## Done when

- `docs/design/calls.md` treats two cases: the code of the called function is part of the question, or it is not.
- For the second case it says when two calls count as the same, for example the same function with the same
  arguments and the same memory, in the same order. It says what may be different after a call, and how the claim
  and the answer name what is taken for granted.
- It says what happens with addresses. The same function is usually at another place in the new build.
- The definitions compile in Lean next to [today's statement](../Matchmark/Trusted/Claim.lean), without changing
  it.
- They give the answer that one expects for three small pairs: the same calls with other calculations around
  them, two calls in the other order where the first one changes what the second one reads, and a call that is
  left out.
- New tasks cut the work into pieces for one sitting each.

## Notes

`equivalent` says that both sides return. So a claim also has to say that a function which is not part of the
question returns. Functions that call themselves need a rule, and so do functions that never return.

Others have treated calls to the same function as one unknown function with the same result for the same
arguments: [regression verification](https://doi.org/10.1002/stvr.1472) and
[SymDiff](https://github.com/boogie-org/symdiff), both for source code or an intermediate language.
