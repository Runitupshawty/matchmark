---
title: Make the compiler pairs really differ
milestone: 2
order: 45
status: open
needs: compiler-pairs
size: medium
touches: benchmarks/arithmetic, tools/pairs.py, tools/test_pairs.py, docs/roadmap.md
check: tools/check.sh
---

## Goal

The pairs in `benchmarks/arithmetic/` are too easy. They come from ten functions with other numbers in
them, and in all 100 pairs both sides have the same instructions, only in another order or with other
registers. That all of them get a verdict says nothing about
[milestone 2](../docs/roadmap.md#2-settle-arithmetic). Replace them by pairs that somebody would really
ask about.

## Done when

- There are 100 pairs from at least 60 functions. No two functions are the same but for their numbers.
- At least 40 pairs compare two ways to write a function in C, for example the smaller of two numbers
  with a comparison and with a mask. The others compare one function at two optimization levels.
- In at least 80 pairs the two sides differ in more than the order and the registers. `tools/pairs.py
  build` counts these pairs and prints the number, and `tools/test_pairs.py` checks it for `pairs.json`.
- The kinds of functions are absolute value and sign, smallest and largest, limiting to a range,
  averages, sums that stop at the largest number, counting bits, parity, reversing bits and bytes,
  rounding to a multiple and to a power of two, multiplying and dividing by a constant, packing and
  unpacking fields, hashes, checksums and one step of a CRC.
- The table is recorded again, and the roadmap says how many pairs get a verdict today.

## Notes

Many of the new pairs will come out as `unknown`: comparisons, shifts and conditions with a limit are
still being built. Do not leave out a function for that reason. The table is there to show it.

Both ways to write a function have to give the same result for every input, because the pairs have no
conditions. Try them on many inputs with an ordinary C compiler before you trust them.

A name such as `min.compare` and `min.mask` can tell the tool which functions belong together. The
compiler turns many ways to write a function into the same code. Then try another way or another
optimization level.

### Attempt notes

Correction, added after the attempt: the table on this branch is wrong. The folder still held an older
build of Matchmark. With a fresh build, `average` and `parity` are `equivalent`, in 22 and 13 seconds. `min`
and `max` are `unknown`, because the model does not cover branches yet. The task has also been cut into
smaller ones since: `pair-two-ways`, `pairs-that-choose`, `pairs-about-bits` and `pairs-with-constants`.

An initial five-pair slice is on the attempt branch. A host C compiler was used to compare
each pair on 100,000 sampled inputs, including boundary values. Sampling is not a proof.

This slice is unfinished and is not ready to merge. In particular, the builder links object
files to resolve local branches but must check that control flow and relocations cannot reach
outside the extracted function; it currently does not do that. It also needs repeatable C
input checks, a measure of differences beyond registers and instruction order, 95 more pairs,
updated documentation and all checks. The existing corpus-size test intentionally fails on
the five-pair slice. The available toolchain generated branches for the comparison pairs.
