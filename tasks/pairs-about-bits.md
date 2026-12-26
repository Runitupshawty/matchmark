---
title: Add pairs of functions that move and count bits
milestone: 2
order: 44
status: done
needs: pair-two-ways
size: medium
touches: benchmarks/arithmetic/bits.c, benchmarks/arithmetic/bits.json
check: tools/check.sh
---

## Goal

Add `bits.c` to the [list of compiler pairs](../benchmarks/arithmetic/README.md), with functions that
programmers write in more than one way: counting the bits that are one, parity, reversing bits and bytes,
finding or clearing the lowest or highest one, filling up below the highest one, rotating, swapping
fields, and packing and unpacking fields with and without a sign.

## Done when

- `bits.c` has at least 20 functions, each in two or three ways. No two functions are the same but for
  their numbers.
- `bits.json` has at least 30 pairs in which neither side has a branch.
- `tools/pairs.py try bits` finds no difference.
- The pull request shows the table from `tools/pairs.py run bits --output bits-results.md`. Do not commit
  the table: `varied-compiler-pairs` makes one for all pairs.

## Notes

Write the functions yourself, so that there is no question about licences. A function takes one to three
numbers. It has no loop, no memory and no call.

The compiler recognises many ways and makes the same code from them. For example, `(x << 5) | (x >> 27)`
and `(x << 5) + (x >> 27)` give the same instructions. Then find another way.

That a pair gets no verdict is no reason to leave it out. The list is there to show it. But if a pair
comes out as `different`, find out which of the two ways is wrong.
