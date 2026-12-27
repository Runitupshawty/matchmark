# 7. A frame first, then the common processors

*Decided on 27 December 2026.* It answers what [decision 3](0003-risc-v-first.md) left open: which processors
come after RV32I and Armv6-M.

The goal is any processor. This is the order:

1. a [frame](../roadmap.md#6-a-frame-for-every-processor) that holds what all processors have in common, so
   that a new one only brings what is different about it,
2. Armv7-M, the instruction set of the Cortex-M3 and M4, as the first one on this frame,
3. 64-bit RISC-V, 64-bit Arm, x86-64, and then 32-bit Arm,
4. interrupts and devices, for the processors that are there by then,
5. TriCore and PowerPC VLE, and after them the less common ones.

## Why the frame comes first

Two processors are there, each with files of its own. That was right for the second one, because one example
does not show what processors have in common. Now there are two examples. Without a frame, each further
processor would need its own copy of the statement, the search and the tools, and each repair would have to
be made in all of them.

It also decides who can add a processor. With the frame, that is anyone who has its manual and a way to run
its code.

## Why Armv7-M is the first one on it

It has the registers, the flags and the function calls of Armv6-M, and adds instructions. So the work that is
new is about the frame. Cortex-M3 and M4 are also in very many devices.

## Why the common ones come next

Most people who could use Matchmark, or could help with it, have programs for one of these. There is also
more to compare a model with. All four run in QEMU. For RISC-V there is the official
[formal model](https://github.com/riscv/sail-riscv), and for 64-bit Arm [one made from Arm's own
description](https://github.com/rems-project/sail-arm).

## Why interrupts and devices come before the less common processors

What `equivalent` means for code that talks to a device has to be settled once, for all processors. That is
easier with processors that many people have on their desk.

## Why TriCore and PowerPC VLE come later

They are harder to check. We found no formal model of either that is ready to use, and QEMU
[does not run VLE code](https://github.com/qemu/qemu/blob/v11.2.0/target/ppc/translate.c#L5061). By then there
should be a way to run the comparison on a real board.

## What would change the decision

- Somebody who brings a processor. If the model passes the same checks as the others, it is welcome at any
  time, whatever its place in this list.
- A user with a real pair of programs for one of the later ones, as in decision 3.
