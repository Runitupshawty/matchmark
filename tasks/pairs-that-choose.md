---
title: Add pairs of functions that choose and limit
milestone: 2
order: 43
status: open
needs: pair-two-ways
size: medium
touches: benchmarks/arithmetic/choose.c, benchmarks/arithmetic/choose.json
check: tools/check.sh
---

## Goal

Fill `choose.c` in the [list of compiler pairs](../benchmarks/arithmetic/README.md) with functions that
programmers write in more than one way: absolute value and sign, the smaller and the larger of two or
three numbers, limiting a number to a range, averages, sums and differences that stop at the largest or
smallest number, and comparisons that give 0 or 1.

## Done when

- `choose.c` has at least 20 functions, each in two or three ways. No two functions are the same but for
  their numbers. Signed and unsigned versions count as two functions.
- `choose.json` has at least 30 pairs in which neither side has a branch. Pairs with a branch come on
  top of that. Keep them, the work on branches needs them.
- `tools/pairs.py try choose` finds no difference.
- The pull request shows the table from `tools/pairs.py run choose --output choose-results.md`. Do not
  commit the table: `varied-compiler-pairs` makes one for all pairs.

## Notes

Write the functions yourself, so that there is no question about licences. A function takes one to three
numbers. It has no loop, no memory and no call.

The compiler recognises many ways and makes the same code from them. For example, it turns the usual
mask for the smaller of two numbers into a branch, just like the comparison. Then find another way.

That a pair gets no verdict is no reason to leave it out. The list is there to show it. But if a pair
comes out as `different`, find out which of the two ways is wrong.
