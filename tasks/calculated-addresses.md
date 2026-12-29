---
title: Prove claims about table lookups
milestone: 3
order: 135
status: open
needs: prove-memory, branches-out-of-the-code
size: medium
touches: Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/design/beyond-straight-line.md, examples
check: tools/check.sh
---

## Goal

Code with table lookups should get `equivalent` when both sides do the same. In `table[x & 15]` the address
depends on the input. It can be that of any
[cell](../docs/design/beyond-straight-line.md#calculated-addresses) of the table, but
no other one. Cover loads and stores at such addresses in parts of a known size.

## Done when

- Two functions that read the same element of a table of 16 words, and calculate its address in two ways, are
  `equivalent`. If one of them reads the next element, they are not.
- The same pair is not `equivalent` if the index can be 16. The reason names an input.
- `buffer[i] = x; return buffer[j];` is `equivalent` to code that returns `x` if `i` is `j`, and what the buffer held
  before if not.
- The pull request says how long a proof takes for tables of 16, 64 and 256 words, and `docs/how-it-works.md` says how
  large a table can be.

## Notes

A load chooses between the cells of its part, with one condition for each: the address is that of this cell. A store
gives each cell a choice between what it held and the new number. A place at the index `code.length + 1` gets the case
that the address is none of them, and the solver has to show that no run is there.

A pointer that goes on by a number calculated without a branch has such an address too. For `if (c == '\\') p++;` a
compiler can add the result of the comparison to `p`.

A claim cannot say what a table holds. Two versions of a checksum, one with a table and one without, are the same
only because the table has the right numbers. [whole-function-examples](whole-function-examples.md) covers that.
