---
title: Make the compiler pairs really differ
milestone: 2
order: 45
status: open
needs: compiler-pairs, pairs-that-choose, pairs-about-bits, pairs-with-constants
size: small
touches: benchmarks/arithmetic, tools/test_pairs.py, docs/roadmap.md
check: tools/check.sh
---

## Goal

The first 100 pairs in `benchmarks/arithmetic/` are too easy. They come from ten patterns with other
numbers in them, and in all of them both sides have the same instructions, only in another order or with
other registers. That all of them get a verdict says nothing about
[milestone 2](../docs/roadmap.md#2-settle-arithmetic). `choose`, `bits` and `constants` have pairs that
somebody would really ask about. Make them the list that counts.

## Done when

- Only ten easy pairs are left, one for each pattern.
- There are at least 100 pairs in which neither side has a branch, from at least 60 functions.
  `tools/test_pairs.py` checks both numbers.
- `results.md` is recorded again for all pairs, with those that have a branch counted separately.
- `README.md` of the list says how the pairs are made today, and no longer that all of them are easy.
- The roadmap says how many pairs get a verdict today.

## Notes

If there are fewer than 100 pairs or 60 functions, write the missing ones here.

Up to 120 seconds for each pair, four at a time, can take most of an hour. Let it run in the background.
