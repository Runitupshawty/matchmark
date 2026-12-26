---
title: Add pairs of functions that calculate with constants
milestone: 2
order: 44
status: open
needs: pair-two-ways
size: medium
touches: benchmarks/arithmetic/constants.c, benchmarks/arithmetic/constants.json
check: tools/check.sh
---

## Goal

Add `constants.c` to the [list of compiler pairs](../benchmarks/arithmetic/README.md), with functions that
programmers write in more than one way: multiplying and dividing by a constant, remainders, rounding up
and down to a multiple, numbers with a fixed point, hashes, checksums whose carry is added again, and one
or a few steps of a CRC.

## Done when

- `constants.c` has at least 20 functions, each in two or three ways. No two functions are the same but
  for their numbers.
- `constants.json` has at least 30 pairs in which neither side has a branch.
- `tools/pairs.py try constants` finds no difference.
- The pull request shows the table from `tools/pairs.py run constants --output constants-results.md`. Do
  not commit the table: `varied-compiler-pairs` makes one for all pairs.

## Notes

Write the functions yourself, so that there is no question about licences. A function takes one to three
numbers. It has no loop, no memory and no call.

RV32I has no instructions to multiply or divide. The compiler makes shifts and sums from `x * 10` and from
`x / 8`, but a call from `x / 5` and from a product with a large constant. Write those with shifts and
sums yourself. A division by 3, for example, is a sum of shifted numbers with a correction at the end, and
the correction can be written in several ways.

The compiler recognises many ways and makes the same code from them. For example, `x * 10` and
`(x << 3) + (x << 1)` give the same instructions, and so do a step of a CRC with a condition and one with a
mask. Then find another way.

That a pair gets no verdict is no reason to leave it out. The list is there to show it. But if a pair
comes out as `different`, find out which of the two ways is wrong.
