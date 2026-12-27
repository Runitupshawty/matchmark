---
title: Add Arm examples
milestone: 4
order: 80
status: done
needs: arm-different, arm-equivalent
size: small
touches: examples, tools/examples.py, examples/evidence.py, docs/roadmap.md
check: tools/check.sh
---

## Goal

Add examples for Armv6-M next to those for RISC-V, for what the six instructions can do.

## Done when

- There are at least eight, half of them `different`, each with a truth that was found out by another tool.
- `tools/examples.py rebuild` builds them, and `check` runs them on GitHub.

## Notes

`arm-none-eabi-gcc -mcpu=cortex-m0 -mthumb` or clang can assemble them.
