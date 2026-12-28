---
title: Use conditions about addresses in both searches
milestone: 3
order: 106
status: open
needs: unused-memory
size: small
touches: Matchmark/Prove/Input.lean, Matchmark/Prove/Different.lean, Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove.lean, Tests/Input.lean, Tests/Different.lean, Tests/Equivalent.lean, docs/claim-file.md, examples
check: tools/check.sh
---

## Goal

A claim can say that a register is a multiple of a number, and that two parts of memory are `apart`. Nearly
every claim about code with memory needs these conditions. Both searches should use them. Without that, a claim
with one of them gets `unknown`.

## Done when

- `andi a0, a0, 3` and `li a0, 0` are `equivalent` if `a0` is a multiple of 4, and `different` without this
  condition. An example shows the first.
- The search finds an input that meets the conditions for three parts at three registers, each register a
  multiple of 16 and each part apart from the two others. It also does if one of the registers has to be below
  4096 or has a fixed value.
- If it finds none, the reason says that none was found. That no input meets the conditions, it only says if
  this is certain, such as for `a0 = 1` together with `a0 = 2`.
- If the solver names an input that breaks a condition, the answer does not call it a difference, and the reason
  names the condition.

## Notes

`Input.meeting` settles `equals` and `below`, and sets all other registers to zero. For an address it can try
the next multiple above `k * 2^28`, with another `k` for each register, and check the result with `decide`.
`import Matchmark.Prove.Memory` for that: it has `apart_iff`. Without it Lean would try all 2^32 addresses.

A multiple of `2^k` has zeros in its lowest `k` bits. A `Known` says that without a clause. What another
multiple says about the bits can be left out: the proof can only fail then. `apart` needs no clauses. In the
design, the [check for loads and stores](../docs/design/beyond-straight-line.md#two-cells-that-may-be-the-same)
calculates with it.
