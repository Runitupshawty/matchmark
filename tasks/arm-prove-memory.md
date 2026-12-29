---
title: Prove Armv6-M code with memory and a stack frame equivalent
milestone: 4
order: 270
status: open
needs: arm-memory-differences, arm-prove-branches
size: medium
touches: Matchmark/Prove/ArmEquivalent.lean, Matchmark/Prove/Sat/ArmCheck.lean, Tests/ArmEquivalent.lean, examples, docs
check: tools/check.sh
---

## Goal

Arm code with loads, stores and a stack frame should get `equivalent` where RISC-V code of the same shape does, from
the RISC-V search for proofs on the [image](arm-image.md).

## Done when

- The proof uses `Sat/Memory.lean`, `Sat/Bytes.lean`, `Sat/Apart.lean` and `Sat/Lookup.lean` on the image, and
  `same_memory` of `Sat/Check.lean` for the bytes that the claim compares.
- Arm copies of [`clear-ten-words`](../examples/clear-ten-words/), [`copy-four-words`](../examples/copy-four-words/),
  [`reverse-four-words`](../examples/reverse-four-words/) and [`table-lookup`](../examples/table-lookup/) answer
  `equivalent`, checked by the kernel and by Z3, and each answered `unknown` before.
- The claim of [Claims with memory](../docs/design/cortex-m.md#claims-with-memory) is an example: `different` as it
  stands and `equivalent` with `1c40` on the left. The second needs the target of `pop {r4, pc}` to be the first
  `lr`, so the proof follows the word through the stack.
- Every other example keeps its answer, and the pull request has the time of each Arm example before and after.
- [The roadmap](../docs/roadmap.md#4-arm-cortex-m) and [the design](../docs/design/cortex-m.md) say that Arm code with
  memory can be proved equivalent.

## Notes

The RISC-V tasks [prove-memory](prove-memory.md), [bytes-in-memory](bytes-in-memory.md) and
[separate-buffers](separate-buffers.md) built what this task uses. A stack frame is a part at `sp` with a negative
offset, and its words are at `sp` plus a constant, which `Sat/Place.lean` follows.
