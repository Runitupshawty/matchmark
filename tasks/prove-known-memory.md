---
title: Use the numbers of a constant table in proofs
milestone: 3
order: 132
status: done
needs: known-memory
size: medium
touches: Matchmark/Prove/Sat/Memory.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Lookup.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Tables.lean, docs/how-it-works.md, docs/design/beyond-straight-line.md, examples
check: tools/check.sh
---

## Goal

Code that looks up a number in a constant table should get `equivalent` with code that calculates the same number.

## Done when

- `table[x & 15]` with the squares of 0 to 15 in the table is `equivalent` to a calculation of the square without a
  table. With one wrong number in the table it is `different`, and the answer names the input that reads it.
- A table with the number of set bits of 0 to 15 and two lookups are `equivalent` to a loop over the eight bits of a
  byte.
- A store into a part with known numbers replaces them, also at an address that depends on the input.
- The pull request says how long a proof takes for tables of 16 and 256 words, and which part of the time is the
  solver's.

## Notes

The start gives every cell of memory a row with unknown bits. A cell with a known number gets the row of a constant, as
the numbers in the code do ([known-numbers](known-numbers.md)). `Paths.select` in `Matchmark/Prove/Sat/Lookup.lean`
chooses between rows with the bits of the address. A choice between two constants needs no clauses for a bit that is the
same in both.

A table of 256 constant words with an 8-bit index is a function of 8 bits. The solver gets through all 256 cases if it
decides these bits first.
