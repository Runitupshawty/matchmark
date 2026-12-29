---
title: Add examples of whole functions from a compiler
milestone: 3
order: 130
status: open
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

Two of the three are there: [absolute-branch](../examples/absolute-branch/), with and without a branch, and
[c-without-optimization](../examples/c-without-optimization/), with and without a stack frame.

The table for CRC-32 is constant memory. The claim says with `holds` what is in it ([known-memory](known-memory.md)).
[prove-known-memory](prove-known-memory.md) is about proofs that use these numbers.
