---
title: Add examples of whole functions from a compiler
milestone: 3
order: 130
status: done
needs: limited-loops, prove-memory, try-inputs-with-memory, known-memory
size: medium
touches: examples, tools/examples.py, docs/roadmap.md, tasks
check: tools/check.sh
---

## Goal

[Milestone 3](../docs/roadmap.md#3-whole-functions) lists pairs that have to get a verdict. Add the first three
of them as examples, and write tasks for what stands in their way.

## Done when

- There are examples for an absolute value with and without a branch, for one C function with a stack
  frame at two optimization levels, and for CRC-32 bit by bit and with a table.
- Each has a truth with evidence, and the answer that Matchmark gives.
- For each that is `unknown`, a new task says why and what to do.

## Notes

The three pairs:

- [absolute-branch](../examples/absolute-branch/): absolute value with and without a branch.
- [c-without-optimization](../examples/c-without-optimization/): one C function without optimization, with a stack
  frame, and optimized, without one.
- [crc32-table](../examples/crc32-table/): CRC-32 of a buffer of 0 to 4 bytes, bit by bit and with a table of 256
  words. It is `unknown` ([large-table-lookups](large-table-lookups.md)).
  [crc32-table-wrong](../examples/crc32-table-wrong/) has one wrong word and is `different`.
  [crc32-loop](../examples/crc32-loop/) is CRC-32 too, but without a table: a loop against the same steps unrolled.

The table for CRC-32 is constant memory. The claim says with `holds` what is in it ([known-memory](known-memory.md)).
[prove-known-memory](prove-known-memory.md) is about proofs that use these numbers.
