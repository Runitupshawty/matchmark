---
title: Compare whole functions compiled for the Cortex-M0
milestone: 4
order: 280
status: open
needs: arm-prove-memory, arm-functions-from-elf
size: medium
touches: examples, Tests, docs/roadmap.md, docs/design/cortex-m.md
check: tools/check.sh
---

## Goal

Show that common compiled Cortex-M0 functions without calls get a verdict: functions with a stack frame, branches
and loops, as `arm-none-eabi-gcc -mcpu=cortex-m0 -mthumb` writes them at `-O0` and `-O2`.

## Done when

- At least six functions, each compiled at `-O0` and at `-O2`, are examples, with claims made by `matchmark` from the
  two ELF files: a sum over an array, a copy, a search that returns early, a `switch` that becomes branches, a
  function that keeps values in r4 to r7 and so saves them with `push`, and one that the RISC-V
  [`whole-function-examples`](whole-function-examples.md) task also has.
- Each pair answers `equivalent`, and a version with a planted mistake in the C source answers `different`. Each
  answer that is `unknown` names its reason, and the reason has a task.
- The examples run in `tools/check.sh examples` with their time.
- [The roadmap](../docs/roadmap.md#4-arm-cortex-m) lists what the examples show.

## Notes

The claims need a `scratch` part below `sp` for the frame and `sp` a multiple of four. Functions that call
another one, `__aeabi_idiv` for a division included, wait for [arm-calls](arm-calls.md). Keep the C sources and the
compiler's version next to each example.
