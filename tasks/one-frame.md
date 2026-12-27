---
title: Write down what a processor has to bring
milestone: 6
order: 60
status: open
needs: arm-examples
size: medium
touches: docs/design/any-processor.md, tasks
check: tools/check.sh
---

## Goal

[Milestone 6](../docs/roadmap.md#6-a-frame-for-every-processor) gives everything that processors have in common
one place. Before anything is moved, write down what that is, and what a new processor still has to bring.

## Done when

- `docs/design/any-processor.md` goes through every file that is about RV32I or Armv6-M. For each it says what is
  the same for both, what is the same with other numbers, and what is different.
- It says what a processor has to bring, as Lean definitions that were tried out with both of today's models.
- It decides whether there is one statement for all processors or one for each, with the reasons.
  [So far](../docs/design/cortex-m.md#a-statement-of-its-own) each has its own.
- It says how an answer and a certificate name a model that nobody else has read yet.
- New tasks cut the change into pieces for one sitting each. No piece changes an answer of an example or of the
  benchmark. The last one brings [the guide for adding a processor](../docs/adding-a-processor.md) up to date.

## Notes

What a verdict rests on has to stay small enough to read in one sitting. If one statement for all processors
makes it harder to see what a verdict means, that is a reason against it.
