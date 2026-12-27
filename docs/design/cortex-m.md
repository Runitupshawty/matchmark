# Arm Cortex-M

How Matchmark gets its second processor ([milestone 4](../roadmap.md#4-arm-cortex-m)): Armv6-M, the
instruction set of the Cortex-M0 and M0+. Matchmark searches for and proves differences in its modeled straight-line Arm code; it does not yet prove equivalence. A small model was [tried
out](#what-has-been-tried) in Lean and compared with QEMU.

The start is the same as for RISC-V: code that only calculates and then returns. Memory, branches,
calls, interrupts, faults and timing are not covered. Whatever the model does not cover gets no
verdict.

## First instructions

A *halfword* is 16 bits. In the table the highest bit comes first. `d`, `n` and `m` are the numbers of
registers from r0 to r7, and `i` is a constant that is never negative.

| Bits | Instruction | What it does | Flags it sets |
|---|---|---|---|
| `0001100mmmnnnddd` | `adds Rd, Rn, Rm` | adds | N Z C V |
| `0001101mmmnnnddd` | `subs Rd, Rn, Rm` | subtracts `Rm` from `Rn` | N Z C V |
| `00100dddiiiiiiii` | `movs Rd, #i` | puts a constant into `Rd` | N Z |
| `0100000000mmmddd` | `ands Rd, Rm` | bitwise and | N Z |
| `0100000011mmmddd` | `lsrs Rd, Rm` | shifts right and fills up with zeros | N Z C |
| `0100011101110000` | `bx lr` | returns | none |

Every other halfword is not covered, among them all 32-bit instructions. Encodings that the manual
calls UNPREDICTABLE are never covered, even if a disassembler has a name for them.

## State and results

The state is r0 to r14 (r13 is the stack pointer `sp`, r14 the return address `lr`) and the four flags
N, Z, C and V. The program counter is not a register here: it is the place in the code, as in the
RISC-V model.

A run has the [same shape](beyond-straight-line.md#what-a-run-is) as on RISC-V: `Next`, `step` and
`Returns`. `bx lr` ends it. The lowest bit of `lr` has to be one, because that says that the caller
runs Thumb code, the only kind that this processor has. The target is `lr` with this bit cleared. If
the bit is zero, the real processor faults, so the step is not covered. Exception return in handler
mode, which can restore state from the stack, is not modeled; the recorded target is the return value
with its lowest bit cleared.

The result is the target, the registers and the flags. Which of them count is up to the claim. For a
function that others call, the
[procedure call standard](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst)
(sections 6.1.1 and 6.1.2) says:

- r0 holds the result, and r1 the other half if it has 64 bits,
- r2, r3 and r12 may change, and `lr` too,
- r4 to r8, r10, r11 and `sp` have to be what they were, and r9 depends on the platform,
- the flags mean nothing after a return.

So `"mayDiffer": ["r2", "r3", "r12", "lr"]` without flags is a good start for most functions.

## Traps

- `lsrs` by a register uses the lowest *eight* bits of the amount, not five as on RISC-V. By 0, the C
  flag stays as it was. By 32, the result is zero and C is the old bit 31. By more, both are zero.
- After `subs`, C means "no borrow": it is one if `Rn` is not below `Rm` as unsigned numbers.
- `ands` and `movs` leave C and V as they were, and `lsrs` leaves V.
- The flags at the start can be anything, and an instruction can keep one of them until the end.
- `Rd` can be the same register as `Rn` or `Rm`.

## Claim file

```json
{
  "processor": "armv6-m",
  "left": ["4008", "4770"],
  "right": ["4008", "4008", "4770"],
  "assume": [{"register": "lr", "bit": 0, "equals": 1}],
  "mayDiffer": ["r2", "r3", "r12", "lr"]
}
```

This compares `ands r0, r1` done once with the same done twice.

- Code is a list of halfwords with four digits each, in the order in which they stand in memory.
- New conditions: a single bit of a register, as above, and a flag: `{"flag": "C", "equals": 1}`.
- `"compareFlags": true` compares the flags as well. Without it they may differ.
- The condition on `lr` has to stand in the claim. Without it there are inputs for which the code does
  not return, and then nothing can be `equivalent`. Matchmark does not add it silently.

## A statement of its own

There are two ways to get a second processor into the files that verdicts rest on:

1. One statement for all processors, with the kind of state, the instructions and the run as
   parameters.
2. A statement for Arm next to the one for RISC-V.

We take the second. Whoever wants to know what a verdict means has to read the statement, and without
parameters it is easier to read. RISC-V statements and proofs also stay exactly as they are. The price
is that some lines are there twice. If a third processor comes, this can be decided again.

So `Matchmark/Trusted/Armv6M.lean` holds the model and `Matchmark/Trusted/ArmClaim.lean` the claim and the two
verdicts. `ClaimFile`, `Challenge` and `Project` look at the processor that the claim names. Everything
outside of `Matchmark/Trusted/` should exist once and get what differs passed in.

## Comparison with other tools

As for [RISC-V](../model-check.md), with two tools that others wrote:

- **Decoding.** All 65,536 halfwords go through the model and through GNU `objdump`
  (`-D -b binary -m arm -M force-thumb`). For the six instructions, the operation and all operands have
  to agree. For every other halfword the model has to say "not covered". Some halfwords are the first
  half of a 32-bit instruction, so each is given to `objdump` on its own. It also has names for some
  encodings that the manual calls UNPREDICTABLE.
- **Results.** `qemu-system-arm -M microbit -nographic -semihosting` runs code for a Cortex-M0 without
  an operating system, on Linux and macOS. The harness sets registers and flags right before the
  instruction and reads all of them right after it. At least 200 runs for each instruction, with all 16
  combinations of flags at the start and with the numbers from the [traps](#traps).
- **`bx lr`** with an odd and an even `lr` needs a harness that notices the fault.

If they disagree, the manual decides: the
[Armv6-M Architecture Reference Manual](https://developer.arm.com/documentation/ddi0419/latest). In issue
C, A5.1 and A5.2 have the encodings and A6.7 each instruction. It may not be copied into this
repository.

## What has been tried

- **In Lean:** a model of `adds`, `subs`, `ands`, `lsrs` and `bx lr` with all flags, and a proof that
  `ands` done twice is the same as done once, using only Lean's three standard axioms.
- **In QEMU 11.2.0:** 400 runs from a fixed seed, 100 for each of `adds`, `subs`, `ands` and `lsrs`, with
  all combinations of flags at the start. The results in r0 and r1 and the flags were the same as in
  the Lean model.

Not tried: decoding, `movs`, the other registers, `bx lr` in QEMU, and a real chip.

## Order

The [tasks](../../tasks/README.md) of milestone 4: decode, step, compare with the other tools, claim and
judge, claim files, differences, proofs, examples, and then the other instructions that calculate.

Armv7-M, the instruction set of the Cortex-M3 and M4, comes later as a processor with a name of its
own. It adds many 32-bit instructions, and code for it should not get a verdict by the rules of
Armv6-M.
