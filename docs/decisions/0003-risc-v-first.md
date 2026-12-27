# 3. RISC-V first, then Arm Cortex-M

*Decided on 25 December 2026. [Decision 7](0007-order-of-processors.md) says what comes after these two.*

The first processor model is RV32I, the smallest RISC-V instruction set, and at first only its
arithmetic. The next one is Armv6-M, the instruction set of the Cortex-M0 and M0+. The order after
that is open.

## Why RISC-V first

- **It is small and written down exactly.** Every instruction has 32 bits, the arithmetic has no
  hidden state such as flags, and the [manual](https://docs.riscv.org/reference/isa/unpriv/rv32.html)
  is free. A first model can be read by one person in one sitting.
- **There is a lot to compare with:** GNU objdump, QEMU and the official
  [formal model in Sail](https://github.com/riscv/sail-riscv).
- The hard part, from a question to a proof that six checkers accept, is the same for every
  processor. It should not wait for a big model.

## Why Cortex-M next

"Does the new code still do the same?" comes up again and again with the firmware of small
controllers, and Cortex-M is one of the most common kinds of them. Armv6-M is its smallest
instruction set. [The plan](../design/cortex-m.md) says how the model will look.

## What would change the decision

A user with a real pair of programs for another processor. PowerPC VLE and TriCore are likely ones,
because many controllers in cars use them. [Processor models](../research/processor-models.md) lists
what exists for each.
