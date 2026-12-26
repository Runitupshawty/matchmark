---
title: Collect 100 pairs of code from a compiler
milestone: 2
order: 40
status: open
needs:
size: medium
touches: benchmarks/arithmetic, tools/pairs.py, tools/test_pairs.py, tools/check.sh, .github/workflows/benchmark.yml, docs/roadmap.md
check: tools/check.sh
---

## Goal

[Milestone 2](../docs/roadmap.md#2-settle-arithmetic) is done when at least 95 of 100 pairs that a
compiler made from small C functions get a verdict within two minutes each. Collect these pairs and
write the tool that measures it.

## Done when

- `benchmarks/arithmetic/` has the C source of the functions and one file with the pairs: name, the
  machine code of both sides as in a [claim file](../docs/claim-file.md), the registers that may
  differ, and the compiler with its options.
- There are 100 pairs whose two sides are not the same code. The functions are of different kinds:
  bit tricks, rounding, clamping, byte order, small checksums, hashes, fixed-point arithmetic, packing
  and unpacking fields, comparisons.
- `python3 tools/pairs.py build` makes the pairs again from the sources. `python3 tools/pairs.py run`
  asks Matchmark about all of them, several at a time, and writes a table with the verdict and the
  seconds for each. `--only NAME` asks about one.
- A workflow runs it once a week and by hand, and keeps the table as an artifact. It is not part of
  `tools/check.sh`, but `tools/test_pairs.py` is, and checks the tool without a compiler.
- The table of today is in the repository, with how many get a verdict.

## Notes

Leave out functions that need more than RV32I arithmetic: no loops, no memory, no calls, and no `*`,
`/` or `%` unless the compiler makes shifts and sums from them. The options `-march=rv32i -mabi=ilp32
-ffreestanding` and `-O1`, `-O2`, `-Os` or `-O3` give different code for many functions. `tools/examples.py`
shows how the examples are built, and what to do about relocations.

Write the functions yourself, so that there is no question about licences.

Do not change the search to make a number look better here. What does not get a verdict is the
result that the next task starts from.

The existing `tools/examples.py` extracts `.text` with `objcopy` but does not check for
relocations. The pair builder must reject or resolve relocations before treating extracted words as
a standalone function. The benchmark also needs to reject instructions outside the supported
straight-line RV32I subset, rather than silently counting unsupported compiler output.
