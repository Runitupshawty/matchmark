# Arm Cortex-M

How Matchmark handles Armv6-M, the instruction set of the Cortex-M0 and M0+
([milestone 4](../roadmap.md#4-arm-cortex-m)). For code that calculates, branches, loops and returns with `bx`,
Matchmark can prove that two pieces of modeled code do the same, or that they differ. A proof that they do the same
needs a [limit](../how-it-works.md#loops) for the rounds of each loop
([planned](../../tasks/arm-loops-in-step.md): loops without one).

Not covered: memory other than the words behind the code, calls, interrupts, faults and timing.
Whatever the model does not cover gets no verdict. [Branches, memory and the stack](#branches-memory-and-the-stack)
says how branches and returns work, how the model covers the rest, and which task does each part.

Armv7-M, the instruction set of the Cortex-M3 and M4, is not covered. It is
[planned](../roadmap.md#6-a-frame-for-every-processor) as a processor with a name of its own: it adds many
32-bit instructions, and code for it must not get a verdict by the rules of Armv6-M.

## First instructions

A *halfword* is 16 bits. Matchmark covers only chips that store the lowest byte of a number first, as all
Cortex-M0 and M0+ chips do: a halfword of code and a word behind it stand in memory with their lowest byte
first. In the table the highest bit comes first. `d`, `n`, `m` and `t` are the numbers of registers from r0 to
r7, and `i` is a constant that is never negative, except in the branches, where it has a sign; `cccc` is
[a condition](#branches). In the last column, `covered` means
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
| `010001110mmmm000` | `bx Rm` | [return](#returns) to the address in `Rm` | none | covered |
| `01001tttiiiiiiii` | `ldr Rt, [pc, #4 * i]` | load a word behind the code | none | covered |
| `1011001000mmmddd` | `sxth Rd, Rm` | sign extend halfword | none | covered |
| `1011001001mmmddd` | `sxtb Rd, Rm` | sign extend byte | none | covered |
| `1011001010mmmddd` | `uxth Rd, Rm` | zero extend halfword | none | covered |
| `1011001011mmmddd` | `uxtb Rd, Rm` | zero extend byte | none | covered |
| `1011101000mmmddd` | `rev Rd, Rm` | reverse bytes | none | covered |
| `1011101001mmmddd` | `rev16 Rd, Rm` | reverse bytes in halfwords | none | covered |
| `1011101011mmmddd` | `revsh Rd, Rm` | reverse and sign extend halfword | none | covered |
| `1011111100000000` | `nop` | do nothing | none | covered |
| `1101cccciiiiiiii` | `b<c> label` | [branch](#branches) if `c` holds | none | covered |
| `11100iiiiiiiiiii` | `b label` | [branch](#branches) | none | covered |

`lsls` by zero is also named `movs Rd, Rm`. Uppercase register bits extend the register number to r0 to r14;
encodings involving `pc` are not covered. Flags not listed are preserved. `add Rd, Rm` with `sp` as either register
is the manual's ADD (SP plus register) and adds the same way. `mov r8, r8` (`46c0`) is the `nop` of older code;
objdump prints it as `nop`, Matchmark as `mov r8, r8`. The other hints after `bf00` are not covered.
The manual calls some encodings UNPREDICTABLE; these are never covered.

Address calculations with `pc` and those that add a constant to `sp`, other loads, stores, stack operations,
calls and system instructions are not covered. Neither is any 32-bit instruction.
[Branches, memory and the stack](#branches-memory-and-the-stack) has the tasks that cover memory, the
stack and calls.

## Words behind the code

Assemblers put constants that do not fit into an instruction behind the code, and `ldr Rt, [pc, #4 * i]`
loads them. The manual's LDR (literal) reads the word at the address of the instruction plus 4, rounded down
to a multiple of four, plus `4 * i`. Matchmark reads that word from the listed code only, the lower halfword
first, so the address of the code has to be known up to a multiple of four. A claim says with `"align": 4`
that both pieces of code start at a multiple of four, which is where assemblers and linkers put a function
that loads such words; in the code given, the instruction at halfword `k` then loads halfwords `2 * ((k + 2) / 2)
+ 2 * i` and the one after it, with `/` rounding down. Without `align` the load is not covered, and neither is a
load whose word is not completely in the list. The load changes only Rt and no flags.

The words behind the code are numbers, not instructions. They follow a `bx` or a `b`, so no way through the code
gets to them. A halfword can be both: code may also be read as a word, as in a `bx lr` that is the lower half of a
loaded word, and a branch can lead into a word that is loaded. The model gives each halfword the meaning of its bits
wherever it is used.

## Branches, memory and the stack

Compiled functions for the Cortex-M0 branch, load and store, and keep a frame on the stack.
[Branches](#branches) and [`bx Rm`](#returns) are covered. The instructions in this table are not. Each link goes
to the task that covers it, named in [the tasks](#the-tasks). The bits are written as in the first table; `r` is a
bit of a register list, and `S` and `J` are bits of the offset of `bl`.

| Bits | Instruction | What it does | Task |
|---|---|---|---|
| `01101iiiiinnnttt` | `ldr Rt, [Rn, #4 * i]` | load a word | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101100mmmnnnttt` | `ldr Rt, [Rn, Rm]` | load a word | [memory](../../tasks/arm-memory-in-the-model.md) |
| `10011tttiiiiiiii` | `ldr Rt, [sp, #4 * i]` | load a word | [memory](../../tasks/arm-memory-in-the-model.md) |
| `01111iiiiinnnttt` | `ldrb Rt, [Rn, #i]` | load a byte | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101110mmmnnnttt` | `ldrb Rt, [Rn, Rm]` | load a byte | [memory](../../tasks/arm-memory-in-the-model.md) |
| `10001iiiiinnnttt` | `ldrh Rt, [Rn, #2 * i]` | load a halfword | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101101mmmnnnttt` | `ldrh Rt, [Rn, Rm]` | load a halfword | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101011mmmnnnttt` | `ldrsb Rt, [Rn, Rm]` | load a signed byte | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101111mmmnnnttt` | `ldrsh Rt, [Rn, Rm]` | load a signed halfword | [memory](../../tasks/arm-memory-in-the-model.md) |
| `01100iiiiinnnttt` | `str Rt, [Rn, #4 * i]` | store a word | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101000mmmnnnttt` | `str Rt, [Rn, Rm]` | store a word | [memory](../../tasks/arm-memory-in-the-model.md) |
| `10010tttiiiiiiii` | `str Rt, [sp, #4 * i]` | store a word | [memory](../../tasks/arm-memory-in-the-model.md) |
| `01110iiiiinnnttt` | `strb Rt, [Rn, #i]` | store a byte | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101010mmmnnnttt` | `strb Rt, [Rn, Rm]` | store a byte | [memory](../../tasks/arm-memory-in-the-model.md) |
| `10000iiiiinnnttt` | `strh Rt, [Rn, #2 * i]` | store a halfword | [memory](../../tasks/arm-memory-in-the-model.md) |
| `0101001mmmnnnttt` | `strh Rt, [Rn, Rm]` | store a halfword | [memory](../../tasks/arm-memory-in-the-model.md) |
| `11001nnnrrrrrrrr` | `ldm Rn!, {list}` | load several words | [stack](../../tasks/arm-stack-in-the-model.md) |
| `11000nnnrrrrrrrr` | `stm Rn!, {list}` | store several words | [stack](../../tasks/arm-stack-in-the-model.md) |
| `1011010Mrrrrrrrr` | `push {list}` | store registers below `sp` | [stack](../../tasks/arm-stack-in-the-model.md) |
| `1011110Prrrrrrrr` | `pop {list}` | load registers from `sp` up | [stack](../../tasks/arm-stack-in-the-model.md) |
| `101100000iiiiiii` | `add sp, #4 * i` | free stack space | [stack](../../tasks/arm-stack-in-the-model.md) |
| `101100001iiiiiii` | `sub sp, #4 * i` | take stack space | [stack](../../tasks/arm-stack-in-the-model.md) |
| `10101dddiiiiiiii` | `add Rd, sp, #4 * i` | address in the stack | [stack](../../tasks/arm-stack-in-the-model.md) |
| `10100dddiiiiiiii` | `adr Rd, label` | address in the code | [addresses](../../tasks/arm-code-addresses.md) |
| `11110Siiiiiiiiii`, `11J1Jiiiiiiiiiii` | `bl label` | call; 32 bits | [calls](../../tasks/arm-calls.md) |
| `010001111mmmm000` | `blx Rm` | call the address in `Rm` | [calls](../../tasks/arm-calls.md) |

None of them sets a flag. `ldrb` and `ldrh` fill the bits
above with zeros, `ldrsb` and `ldrsh` with the sign bit. `ldrsb` and `ldrsh` have no form with a constant offset.
`ldm` writes the address behind the last word back to `Rn` only if `Rn` is not in the list; if it is, assemblers
write `ldm Rn, {list}` without `!`. `M` adds `lr` to the list of `push`, and `P` adds `pc` to the list of `pop`,
so these two move up to nine words and `ldm` and `stm` up to eight. `adr Rd, label` is the manual's ADD (PC plus
immediate): the address of the instruction plus 4, rounded down to a multiple of four, plus `4 * i`.

### Branches

The branch target is a place in the code, counted in halfwords as every place is. For `b<c>` at place `k` the
target is `k + 2 + i`, where `i` is the 8 bits read as a number from -128 to 127; for `b` it is the same with 11
bits, from -1024 to 1023. The manual says the same in bytes: the address of the instruction plus 4 plus twice
the offset. A target outside the list, the place just behind it included, is not covered.

A target in the second half of a 32-bit instruction, such as `bl`, is not covered either. A halfword begins such an
instruction if its highest five bits are `11101`, `11110` or `11111` (manual A5.1), unless it is itself a second
half. The model reads the list from its start to tell. So a number between the instructions whose last halfword has
such bits makes the halfword behind it count as a second half, and a branch to it is refused. That takes a verdict
away and never gives a wrong one.

A branch that is not taken goes on with the next halfword, wherever its target is. A run has no end if a branch
leads to itself or a loop never stops, and then there is no verdict from that input.

| `cccc` | `b<c>` | Branches if |
|---|---|---|
| `0000` | `beq` | Z = 1 |
| `0001` | `bne` | Z = 0 |
| `0010` | `bcs` | C = 1 |
| `0011` | `bcc` | C = 0 |
| `0100` | `bmi` | N = 1 |
| `0101` | `bpl` | N = 0 |
| `0110` | `bvs` | V = 1 |
| `0111` | `bvc` | V = 0 |
| `1000` | `bhi` | C = 1 and Z = 0 |
| `1001` | `bls` | C = 0 or Z = 1 |
| `1010` | `bge` | N = V |
| `1011` | `blt` | N ≠ V |
| `1100` | `bgt` | Z = 0 and N = V |
| `1101` | `ble` | Z = 1 or N ≠ V |

`cccc` = `1110` is `udf` and `1111` is `svc`; neither is covered.

### Returns

Three instructions end a run: `bx lr`, `bx Rm` with any other register up to r14, and `pop` with `pc` in its
list. Each takes a word, `Rm` or the word that `pop` loads into `pc`. Its lowest bit has to be one, because that
says that the target runs Thumb code; if it is zero, the real processor faults, and the step is not covered. The
target of the run is the word with this bit cleared. Exception return in handler mode is not modeled, as for
`bx lr`.

`pop {..., pc}` is a return when it loads the word that `push {..., lr}` stored at the start of the function,
which is how compilers end a function that has a frame. The return address is then the value of `lr` at the
start with its lowest bit cleared, the same target as `bx lr` would have. The model does not rely on this: it
takes whatever word `pop` loads, and the claim compares the targets of both sides as for every return. `pop` does
not change `lr`, so a function that ends with `pop {..., pc}` leaves `lr` as the code before left it.

`mov pc, Rm` and `add pc, Rm` also jump, but to an address that the code calculates, and are not covered.

### Memory

Memory is the same as on RISC-V: every address from 0 to 2^32 - 1 holds a byte, a word stands with its lowest
byte first, and the claim names the [parts of memory](../claim-file.md#memory) that the code may use. The Arm
model takes `Mem`, `Region`, `readMem` and `writeMem` from the RISC-V model, so both read and write memory with the
same definitions.

Armv6-M faults on every access at an address that is not a multiple of its size (manual A3.2): words at
multiples of four, halfwords at multiples of two, and every word of `ldm`, `stm`, `push` and `pop`. RISC-V
allows such an access on some processors, and Matchmark does not cover it there either. So one rule holds for
both: an access is covered only if its address is a multiple of its size and all its bytes are in one part of the
claim, and the part is `write` or `scratch` for a store. Everything else is not covered.

Every address is a register plus a constant or plus another register, and wraps around at 2^32. `ldm Rn` and
`pop` read their words from the lowest address up into the lowest register first; `stm Rn!` and `push` write
them the same way. `push` stores at `sp - 4 * count` and then lowers `sp` by that much, and `pop` raises it
afterwards. These rules hold for register lists:

- An empty list is UNPREDICTABLE and not covered.
- `ldm Rn` with `Rn` in the list does not write back, and `Rn` keeps the loaded word.
- `stm Rn!` with `Rn` in the list stores the old value of `Rn` and then writes back, if `Rn` is the lowest register in
  the list. If it is not the lowest, the manual leaves the stored word UNKNOWN, and the step is not covered.
- `sp` is never in a list; `push` cannot hold `pc`, and `pop` cannot hold `lr`.

`add sp, #4 * i`, `sub sp, #4 * i` and `add Rd, sp, #4 * i` add or subtract a multiple of four and set no flags.

### UNPREDICTABLE and UNDEFINED encodings

The manual calls some encodings UNPREDICTABLE: a real processor may do anything with them. Others are UNDEFINED
and fault. None of them is covered. Among the instructions above these are:

- a register list without registers, in `ldm`, `stm`, `push` and `pop`;
- `bx pc` and `blx pc`;
- `bx` and `blx` whose lowest three bits are not zero (the manual marks them `(0)`);
- `b<c>` with `cccc` = `1110` (`udf`) or `1111` (`svc`);
- a first halfword `11110...` whose second halfword is not that of `bl`; Armv6-M also has `msr`, `mrs`,
  `dsb`, `dmb`, `isb` and `udf` there, which are not covered.

GNU `objdump` prints the empty lists and `bx pc` as instructions. Matchmark does not cover them.

### Claims with memory

An Arm claim names memory with the same keys as a RISC-V one, and uses `"format": 2` for it: `memory` with
`name`, `at`, `offset`, `bytes`, `access` and `holds`, and the conditions `multipleOf` and `apart`. `at` and
`multipleOf` name Arm registers. A function that keeps a frame on the stack needs a `scratch` part below `sp` and
the condition that `sp` is a multiple of four. The procedure call standard asks for a multiple of eight at every
call from outside.

```json
{
  "format": 2,
  "processor": "armv6-m",
  "left": ["b510", "6808", "1c44", "bd10"],
  "right": ["6808", "1c40", "4770"],
  "memory": [
    {"name": "x", "at": "r1", "bytes": 4, "access": "read"},
    {"name": "stack", "at": "sp", "offset": -8, "bytes": 8, "access": "scratch"}
  ],
  "assume": [
    {"register": "lr", "bit": 0, "equals": 1},
    {"register": "r1", "multipleOf": 4},
    {"register": "sp", "multipleOf": 4},
    {"apart": ["x", "stack"]}
  ],
  "mayDiffer": ["r2", "r3", "r12", "lr"]
}
```

The left side is `push {r4, lr}; ldr r0, [r1]; adds r4, r0, #1; pop {r4, pc}`, and leaves its result in r4,
which `pop` restores; the right side is `ldr r0, [r1]; adds r0, r0, #1; bx lr`, and leaves it in r0. So the
two differ in r0. With `adds r0, r0, #1` on the left (`1c40`) they are the same: both return to `lr` with its
lowest bit cleared, `r4` and `sp` are what they were, and the stack is a `scratch` part, which is not compared.

The words behind the code stay part of the code: `ldr Rt, [pc, #4 * i]` reads them from the list, not from
memory, as [described above](#words-behind-the-code).

## State and results

The state is r0 to r14 (r13 is the stack pointer `sp`, r14 the return address `lr`) and the four flags
N, Z, C and V. The program counter is not a register here: it is the place in the code, as in the
RISC-V model. The model lets `sp` hold any number, although its bits 0 and 1 are always zero on a processor, so a
`different` answer can name a value of `sp` that no processor can hold.

A run has the [same shape](beyond-straight-line.md#what-a-run-is) as on RISC-V: `Next`, `step` and
`Returns`. `bx Rm` ends it. The lowest bit of `Rm` has to be one, because that says that the caller
runs Thumb code, the only kind that this processor has. The target is `Rm` with this bit cleared. If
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

## What Arm shares with RISC-V

Branches, loops and memory work on RISC-V, and Arm uses that work instead of writing it again.

**Definitions.** The Arm model takes the memory of the RISC-V model as it is: `Mem`, `Region`, `allowed`,
`readMem` and `writeMem` from `Matchmark/Trusted/RV32.lean`. So the meaning of a part of memory, of an aligned
access and of the order of bytes is written once. The Arm claim has parts, known numbers, `multipleOf` and
`apart` with the same fields as `Matchmark/Trusted/Claim.lean`, but with Arm registers, and its `Agree` compares
memory in the same way. The [one statement](../../tasks/one-frame.md) for all processors moves these definitions
to a place of their own.

**The search, through an image.** The search for a proof turns Arm code into RISC-V code that does the same, its
*image*, and runs the RISC-V search on it: following all paths (`Sat/Paths.lean`), places and memory
(`Sat/Place.lean`, `Sat/Memory.lean`, `Sat/Bytes.lean`), lookups in tables, separate parts, loops by rounds and
loops in step. Each Arm instruction becomes the RISC-V calculations that `Sat/Arm.lean` writes for it and proves
right in `translate_like`; a load, a store or a branch becomes the RISC-V instructions that do the same. In
the image, r0 to r14 are `x2` to `x16`, the flags are in `x17` to `x20` as `flagBit` places them, `x21` and
above hold values in between, and `x1` holds the target of a return, which the image leaves with `ret`. A
constant that is too long for one instruction takes `lui` and `addi` into `x31`. A branch with a condition works
out the condition in the highest bit of one register, where N, C and V are already, and needs one RISC-V branch
on the sign of that register and one jump. A branch to a place where no instruction begins goes to a word that
the RISC-V model does not decode, and so does code that the Arm model does not cover. The theorem
`returns_of_image` in `ArmImage.lean` turns every run of the image that returns to an odd address into a run of
the Arm code that ends in the same way, so a proof about the image is one about the Arm code. The image calculates a
flag only where a later instruction can read it, or where the claim compares it at the end. The conditions on
a bit or a flag, which RISC-V claims do not have, enter the search as known bits, as in `Sat/ArmCheck.lean`, and
so does the lowest bit of the target of each return.

The search for a difference also runs on the image, with the RISC-V searches for inputs with and without memory.
Every input that it finds is run on the Arm model, and only an input that shows the difference there is an
answer, proved by `armDifferent_of_shows`.

**What waits for the one statement.** Calls need a statement about calls for Arm, and `Matchmark/Trusted/Calls.lean`
is about RISC-V. An Arm copy of it would be replaced by the one statement, so
[calls](../../tasks/arm-calls.md) waits for it. Branches, memory, the stack, loops and whole functions without
calls do not wait: they change only the Arm model, the Arm claim and the search.

## The tasks

In this order, each for one sitting. A task that changes `Matchmark/Trusted/` needs a reading by somebody else.

1. [arm-branches-in-the-model](../../tasks/arm-branches-in-the-model.md): `b`, `b<c>` and `bx Rm` in the model;
   differences in code with branches.
2. [arm-image](../../tasks/arm-image.md): the image of Arm code and the theorem that carries its runs back.
3. [arm-prove-branches](../../tasks/arm-prove-branches.md): `equivalent` for Arm code with branches and loops.
4. [arm-memory-in-the-model](../../tasks/arm-memory-in-the-model.md): single loads and stores in the model.
5. [arm-memory-in-claims](../../tasks/arm-memory-in-claims.md): memory in Arm claims and claim files.
6. [arm-stack-in-the-model](../../tasks/arm-stack-in-the-model.md): `push`, `pop`, `ldm`, `stm` and `sp`
   arithmetic in the model; `pop {pc}` as a return.
7. [arm-memory-differences](../../tasks/arm-memory-differences.md): differences in Arm code with memory.
8. [arm-prove-memory](../../tasks/arm-prove-memory.md): `equivalent` for Arm code with memory and a stack frame.
   [arm-loops-in-step](../../tasks/arm-loops-in-step.md) does the same for loops without a known limit.
9. [arm-whole-functions](../../tasks/arm-whole-functions.md): whole functions compiled for the Cortex-M0.
10. [arm-code-addresses](../../tasks/arm-code-addresses.md): `adr` and addresses in the code.
11. [arm-calls](../../tasks/arm-calls.md): `bl` and `blx`; waits for the one statement.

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
- **Branches.** `b<c>` runs with every condition and every combination of flags, and `b` with offsets up to the
  smallest and largest. The harness records where each one leads.
- **`bx Rm`** is run with odd and even addresses in every register, by a harness that notices the fault. `sp` cannot
  hold an odd one.

If they disagree, the manual decides: the
[Armv6-M Architecture Reference Manual](https://developer.arm.com/documentation/ddi0419/latest). In issue
C, A5.1 and A5.2 have the encodings and A6.7 each instruction. It may not be copied into this
repository.

Not checked: a real chip ([planned](../../tasks/compare-with-a-board.md)).
