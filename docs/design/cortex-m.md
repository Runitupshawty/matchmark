# Arm Cortex-M

How Matchmark handles Armv6-M, the instruction set of the Cortex-M0 and M0+
([milestone 4](../roadmap.md#4-arm-cortex-m)). For straight-line code that calculates and then returns,
Matchmark can prove that two pieces of modeled code do the same, or that they differ.

Not covered: memory other than the words behind the code, branches, calls, interrupts, faults and timing.
Whatever the model does not cover gets no verdict.

Armv7-M, the instruction set of the Cortex-M3 and M4, is not covered. It is
[planned](../roadmap.md#6-a-frame-for-every-processor) as a processor with a name of its own: it adds many
32-bit instructions, and code for it must not get a verdict by the rules of Armv6-M.

## First instructions

A *halfword* is 16 bits. Matchmark covers only chips that store the lowest byte of a number first, as all
Cortex-M0 and M0+ chips do: a halfword of code and a word behind it stand in memory with their lowest byte
first. In the table the highest bit comes first. `d`, `n`, `m` and `t` are the numbers of registers from r0 to
r7, and `i` is a constant that is never negative. In the last column, `covered` means
that Matchmark handles the instruction. A link means that Matchmark does not cover the instruction: it is
planned, and the link goes to its task.

| Bits | Instruction | What it does | Flags it sets | State |
|---|---|---|---|---|
| `00000iiiiimmmddd` | `lsls Rd, Rm, #i` | shift left | N Z C | covered |
| `00001iiiiimmmddd` | `lsrs Rd, Rm, #i` | shift right with zeros | N Z C | covered |
| `00010iiiiimmmddd` | `asrs Rd, Rm, #i` | shift right with sign | N Z C | covered |
| `0001100mmmnnnddd` | `adds Rd, Rn, Rm` | add | N Z C V | covered |
| `0001101mmmnnnddd` | `subs Rd, Rn, Rm` | subtract | N Z C V | covered |
| `0001110iiinnnddd` | `adds Rd, Rn, #i` | add constant | N Z C V | covered |
| `0001111iiinnnddd` | `subs Rd, Rn, #i` | subtract constant | N Z C V | covered |
| `00100dddiiiiiiii` | `movs Rd, #i` | move constant | N Z | covered |
| `00101nnniiiiiiii` | `cmp Rn, #i` | compare constant | N Z C V | covered |
| `00110dddiiiiiiii` | `adds Rd, #i` | add constant | N Z C V | covered |
| `00111dddiiiiiiii` | `subs Rd, #i` | subtract constant | N Z C V | covered |
| `0100000000mmmddd` | `ands Rd, Rm` | and | N Z | covered |
| `0100000001mmmddd` | `eors Rd, Rm` | exclusive or | N Z | covered |
| `0100000010mmmddd` | `lsls Rd, Rm` | shift left | N Z C | covered |
| `0100000011mmmddd` | `lsrs Rd, Rm` | shift right with zeros | N Z C | covered |
| `0100000100mmmddd` | `asrs Rd, Rm` | shift right with sign | N Z C | covered |
| `0100000101mmmddd` | `adcs Rd, Rm` | add with carry | N Z C V | covered |
| `0100000110mmmddd` | `sbcs Rd, Rm` | subtract with carry | N Z C V | covered |
| `0100000111mmmddd` | `rors Rd, Rm` | rotate right | N Z C | covered |
| `0100001000mmmnnn` | `tst Rn, Rm` | test bits | N Z | covered |
| `0100001001nnnddd` | `rsbs Rd, Rn, #0` | subtract from zero | N Z C V | covered |
| `0100001010mmmnnn` | `cmp Rn, Rm` | compare | N Z C V | covered |
| `0100001011mmmnnn` | `cmn Rn, Rm` | compare negative | N Z C V | covered |
| `0100001100mmmddd` | `orrs Rd, Rm` | or | N Z | covered |
| `0100001101mmmddd` | `muls Rd, Rm` | multiply | N Z | [arm-multiply](../../tasks/arm-multiply.md) |
| `0100001110mmmddd` | `bics Rd, Rm` | clear bits | N Z | covered |
| `0100001111mmmddd` | `mvns Rd, Rm` | invert bits | N Z | covered |
| `01000100Dmmmmddd` | `add Rd, Rm` | add high registers | none | covered |
| `01000101Nmmmmnnn` | `cmp Rn, Rm` | compare high registers | N Z C V | covered |
| `01000110Dmmmmddd` | `mov Rd, Rm` | move high registers | none | covered |
| `0100011101110000` | `bx lr` | return | none | covered |
| `01001tttiiiiiiii` | `ldr Rt, [pc, #4 * i]` | load a word behind the code | none | covered |
| `1011001000mmmddd` | `sxth Rd, Rm` | sign extend halfword | none | covered |
| `1011001001mmmddd` | `sxtb Rd, Rm` | sign extend byte | none | covered |
| `1011001010mmmddd` | `uxth Rd, Rm` | zero extend halfword | none | covered |
| `1011001011mmmddd` | `uxtb Rd, Rm` | zero extend byte | none | covered |
| `1011101000mmmddd` | `rev Rd, Rm` | reverse bytes | none | covered |
| `1011101001mmmddd` | `rev16 Rd, Rm` | reverse bytes in halfwords | none | covered |
| `1011101011mmmddd` | `revsh Rd, Rm` | reverse and sign extend halfword | none | covered |
| `1011111100000000` | `nop` | do nothing | none | covered |

`lsls` by zero is also named `movs Rd, Rm`. Uppercase register bits extend the register number to r0 to r14;
encodings involving `pc` are not covered. Flags not listed are preserved. `add Rd, Rm` with `sp` as either register
is the manual's ADD (SP plus register) and adds the same way. `mov r8, r8` (`46c0`) is the `nop` of older code;
objdump prints it as `nop`, Matchmark as `mov r8, r8`. The other hints after `bf00` are not covered.
The manual calls some encodings UNPREDICTABLE; these are never covered.

Address calculations with `pc` and those that add a constant to `sp`, other loads, stores, stack operations,
branches, calls and system instructions are not covered. Neither is any 32-bit instruction. Planned are
[branches, loops and memory](../../tasks/arm-branches-and-memory.md).

## Words behind the code

Assemblers put constants that do not fit into an instruction behind the code, and `ldr Rt, [pc, #4 * i]`
loads them. The manual's LDR (literal) reads the word at the address of the instruction plus 4, rounded down
to a multiple of four, plus `4 * i`. Matchmark reads that word from the listed code only, the lower halfword
first, so the address of the code has to be known up to a multiple of four. A claim says with `"align": 4`
that both pieces of code start at a multiple of four, which is where assemblers and linkers put a function
that loads such words; in the code given, the instruction at halfword `k` then loads halfwords `2 * ((k + 2) / 2)
+ 2 * i` and the one after it, with `/` rounding down. Without `align` the load is not covered, and neither is a
load whose word is not completely in the list. The load changes only Rt and no flags.

The words behind the code are numbers, not instructions. They follow the first `bx lr`, so nothing runs them;
the code before it may also be read as a word, as in a `bx lr` that is the lower half of a loaded word.

## State and results

The state is r0 to r14 (r13 is the stack pointer `sp`, r14 the return address `lr`) and the four flags
N, Z, C and V. The program counter is not a register here: it is the place in the code, as in the
RISC-V model. The model lets `sp` hold any number, although its bits 0 and 1 are always zero on a processor, so a
`different` answer can name a value of `sp` that no processor can hold.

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
- Register shifts use the low eight amount bits. `asrs` by 32 or more fills the result and C with the sign.
  `rors` by a nonzero multiple of 32 preserves the result and sets C to bit 31.
- Constants are zero extended; the 8-bit forms read their destination before writing it.
- After `subs` or `rsbs`, C means "no borrow": it is one if the first operand is not below the second as
  an unsigned number.
- `adcs` adds C to the sum. `sbcs` is `Rd + ~Rm + C`: with C clear it subtracts one more. After it, C again
  means "no borrow". So the low halves of two 64-bit numbers need `adds` or `subs` and the high halves `adcs`
  or `sbcs`.
- `ands` and `movs` leave C and V as they were, and `lsrs` leaves V.
- `sxtb` and `sxth` copy the sign bit, bit 7 or bit 15, into the bits above; `uxtb` and `uxth` clear them.
- `rev` reverses the four bytes. `rev16` swaps the two bytes within each half. `revsh` swaps the two lowest
  bytes and copies the sign of the result upwards, so its sign is bit 7 of `Rm`. None of these seven changes a
  flag.
- `cmn` with a number is not `cmp` with its negative: C differs for 0, V for 0x80000000.
- The flags at the start can be anything, and an instruction can keep one of them until the end.
- `Rd` can be the same register as `Rn` or `Rm`.
- `mov` and `add` with any register up to r14 leave every flag alone, unlike `movs` and `adds`.
- A `mov` or `add` that writes `sp` clears its lowest two bits (manual B1.4).
- `mov` and `add` can write `lr`, so the return address at the end can differ from the one at the start. The lowest
  bit of `lr` has to be one when `bx lr` runs, not at the start.

## Claim file

```json
{
  "format": 1,
  "processor": "armv6-m",
  "left": ["4008", "4770"],
  "right": ["4008", "4008", "4770"],
  "assume": [{"register": "lr", "bit": 0, "equals": 1}],
  "mayDiffer": ["r2", "r3", "r12", "lr"]
}
```

This compares `ands r0, r1` done once with the same done twice.

- Code is a list of halfwords with four digits each, in the order in which they stand in memory.
- Arm claims have two conditions of their own: a single bit of a register, as above, and a flag:
  `{"flag": "C", "equals": 1}`.
- `"compareFlags": true` compares the flags as well. Without it they may differ.
- The condition on `lr` has to stand in the claim. Without it there are inputs for which the code does
  not return, and then nothing can be `equivalent`. Matchmark does not add it silently.

## A statement of its own

`Matchmark/Trusted/Armv6M.lean` holds the model and `Matchmark/Trusted/ArmClaim.lean` the claim and the two
verdicts. `ClaimFile`, `Challenge` and `Project` look at the processor that the claim names.

The statement for Arm has the same form as the one for RISC-V. [Milestone
6](../roadmap.md#6-a-frame-for-every-processor) brings both together in one statement that takes the processor
model as its parameter ([planned](../../tasks/one-frame.md)).

Outside of `Matchmark/Trusted/`, the searches for both processors share code, and Arm has files of its own for
what differs, such as `ArmDifferent.lean` and `ArmEquivalent.lean` in `Matchmark/Prove/`.

## Comparison with other tools

The model is compared with two tools that others wrote. [How the model is checked](../model-check.md) says
what is recorded and how to repeat it.

- **Decoding.** All 65,536 halfwords go through the model and through GNU `objdump`
  (`-D -b binary -m arm -M force-thumb`). For the covered instructions, the operation and all operands have
  to agree. For every other halfword the model has to say "not covered". Some halfwords are the first
  half of a 32-bit instruction, so each is followed by a 16-bit padding instruction. `objdump` also has names
  for some encodings that the manual calls UNPREDICTABLE.
- **Results.** `qemu-system-arm -M microbit -nographic -semihosting` runs code for a Cortex-M0 without an
  operating system, on Linux and macOS. The harness sets registers and flags right before the instruction and
  reads all of them right after it. Each instruction that calculates has at least 200 runs, with all 16
  combinations of flags at the start and with the numbers from the [traps](#traps).
- **`bx lr`** is run with an odd and an even `lr`, by a harness that notices the fault.

If they disagree, the manual decides: the
[Armv6-M Architecture Reference Manual](https://developer.arm.com/documentation/ddi0419/latest). In issue
C, A5.1 and A5.2 have the encodings and A6.7 each instruction. It may not be copied into this
repository.

Not checked: a real chip ([planned](../../tasks/compare-with-a-board.md)).
