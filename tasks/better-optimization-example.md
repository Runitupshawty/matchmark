---
title: Use a function that the compiler really changes
milestone: 2
order: 110
status: done
needs:
size: small
touches: examples/c-optimization-levels, examples/README.md, examples/evidence.py
check: tools/check.sh
---

## Goal

The example `c-optimization-levels` compiles one C function at two optimization levels, but both sides
come out as the same machine code. So it shows nothing. Choose a function for which they differ.

## Done when

- The two sides in `examples/c-optimization-levels/claim.json` are different code, made by
  `python3 tools/examples.py rebuild` from the same function.
- The truth in `expected.json` was found out again with `examples/evidence.py`.
- Matchmark's answer is recorded in the table, whatever it is.

## Notes

The function should do something that a reader knows, with more than ten instructions: for example the
number of one bits, or rounding up to a power of two.
