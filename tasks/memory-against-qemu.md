---
title: Compare loads and stores with objdump and QEMU
milestone: 3
order: 100
status: open
needs: memory-in-the-model
size: medium
touches: tools/model_check.py, Tests/ModelCheck.lean, Tests/data, docs/model-check.md
check: tools/check.sh
---

## Goal

Extend the [comparison of the model](../docs/model-check.md) to the eight loads and stores.

## Done when

- At least 200 recorded words and 200 recorded runs for each instruction, with positive and negative
  offsets, bytes with the highest bit set, and `x0` as the destination of a load.
- The runs compare all registers and the memory around the address.
- `lake test` compares the model with them without needing the tools, and `docs/model-check.md` has the new
  numbers.

## Notes

QEMU allows addresses that are not a multiple of the size. The model does not cover them, so leave them
out, and check separately that the model refuses them.
