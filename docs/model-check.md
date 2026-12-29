# Checking the processor model against other tools

Every verdict is a statement about a processor model in `Matchmark/Trusted/`: `RV32.lean` for RISC-V and
`Armv6M.lean` for Arm. If a model gets an instruction wrong, verdicts about that instruction are worthless.
So `lake test` compares each model with tools that were written by other people for other purposes. For
[Armv6-M](#armv6-m-decoding) these are objdump and QEMU. For RISC-V they are three:

| Question | Compared with | Cases |
|---|---|---|
| Which instruction does this word stand for? | GNU objdump | 28,488 words |
| Which instruction does this 16-bit halfword stand for? | GNU objdump | all 65,536 halfwords |
| What does the instruction do to the registers? | QEMU and the [Sail RISC-V model](https://github.com/riscv/sail-riscv) | 6,688 runs each, at least 200 for each operation |
| What does a 16-bit calculation do, and where is the next instruction? | QEMU | 2,400 runs |
| What does a 16-bit load or store do to registers and memory? | QEMU | 640 runs |
| Where does a branch in mixed-width code lead? | QEMU | 960 runs |
| Which path does a branch or jump take? | QEMU | 1,792 runs, 256 for each instruction |
| What does a load or store do to the registers and memory? | QEMU | 2,048 runs, 256 for each instruction |

This is testing, not proof. Apart from the halfwords, it covers a sample of the possible words and
inputs, and a mistake that all models share would stay unseen.

## What is in the sample

- **Words:** hundreds of ordinary instructions of every kind; every combination of the `funct3` and
  `funct7` fields for the opcodes of the covered instructions and of `jalr`; words that are one bit
  away from an ordinary instruction; random words. For each branch and `jal x0` there are 200 words and all one-bit changes of one word, covering every offset bit. Loads and stores add 200 words for each `funct3` value under each opcode, including every offset bit and unsupported neighboring encodings. The [instructions that multiply and divide](https://docs.riscv.org/reference/isa/unpriv/m-st-ext.html) add 200 words each, and all one-bit changes of a `mul` and a `div`. Where objdump names an instruction that the model
  does not cover, the model has to refuse the word.
- **Runs:** the smallest and largest numbers, shifts by 31, 32 and 33, random numbers, `x0` as an
  input and as the destination, both inputs in the same register, and a destination that is also an
  input. After each run all 32 registers are compared.
- **Runs with extreme numbers:** every pair of 0, 1, -1 and the smallest and largest signed numbers for each
  operation on two registers; the constants 0, 1, -1, 2047 and -2048 for each operation with a constant, with the
  same numbers and with the numbers next to the constant; shifts by 0, 1 and 31. The registers are always different
  ones and never `x0`, so every result can be seen. `lake test` checks that none of these runs is missing.
- **Runs that multiply or divide:** 200 for each of the eight instructions. 64 of them are every pair of
  0, 1, 2, 7, -7, -1 and the smallest and largest signed numbers, which includes division by zero and the
  smallest number divided by -1. The others are random numbers of all sizes and both signs, with the same
  choices of registers as above. For the special cases there are also direct tests with the results that
  the manual gives.
- **Branch runs:** 256 each of `beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu` and `j`;
  conditional branches go both ways. Inputs include zero, one, signed extremes, equal and
  one-bit-different values, random values, `x0`, and the same register on both sides. Offsets
  go forward and backward, including the largest aligned branch offsets in both directions.
  QEMU records which path was taken and checks that all 32 registers are unchanged.
- **Load and store runs:** 256 each of `lb`, `lbu`, `lh`, `lhu`, `lw`, `sb`, `sh` and `sw`. Offsets are
  positive, negative and zero, including -2048 and 2047. Each byte that is moved has its highest bit set in
  some runs and clear in others. The destination of a load and the stored register are sometimes `x0` or
  the register that holds the address. After each run all 32 registers and the 16 bytes around the address
  are compared, with at least four of those bytes on each side of it. The test also checks that the model
  leaves the bytes next to these 16 alone.

The recorded runs check the registers on return, but not the return target. A few direct tests of the
model fill that gap. They check that odd return addresses have their low bit cleared, as the
[RISC-V manual](https://docs.riscv.org/reference/isa/unpriv/rv32.html) requires for JALR, and that only
multiples of four count as addresses that every processor can return to. They also check that `x0` reads
as zero and that an ordinary step advances one instruction. Not covered: everything that the model
leaves out (exceptions, timing, devices and other threads). Loads, stores and branches are checked against QEMU and by
direct tests; they are not checked against Sail.

QEMU also runs loads and stores at addresses that are not a multiple of their size. The model does not cover
those, so none are recorded. The test instead moves the address of every recorded `lh`, `lhu`, `lw`, `sh` and
`sw` off such a multiple in every possible way, and checks that the model refuses it. The limits on which parts
of memory may be used are rules of this project that QEMU knows nothing about. Only direct tests cover those,
and addresses that go around at 2^32.

One difference is known and handled when recording. For some words objdump prints a shift by 32 or
more even when told that the processor has 32 bits, for example `slli x7,x7,0x24` for `02439393`.
Such shifts exist only on 64-bit processors
([RISC-V manual, RV32I](https://docs.riscv.org/reference/isa/unpriv/rv32.html)). The record says
"not covered" for them.

## 16-bit instructions

The [C extension](https://docs.riscv.org/reference/isa/unpriv/c-st-ext.html) has 16-bit forms of frequent
instructions. `Tests/data/halves.txt` holds the 26,713 halfwords that the model has to cover, each with the
instruction that it stands for. The model has to refuse the other 38,823. A quarter of all halfwords, 16,384,
are among those because their lowest two bits are `11`: they are the lower halves of longer instructions.
`lake test` goes through all 65,536.

The record is made from what objdump prints for each halfword. A second tool, the GNU assembler, checks it:
it gets the 32-bit instruction in each line and has to shorten it to the same halfword, or to one that
stands for the same instruction. Left out of this second check are the lines that change no register.

Objdump and the manual differ in two places, and the record says "not covered" for both:

- Objdump prints shifts by 32 or more, as it does for 32-bit words. The manual keeps them for other uses on
  32-bit processors.
- Objdump prints `6101` as adding 0 to the stack pointer. The manual reserves it.

It also prints some halfwords under the names that they have on 64-bit processors, for example `c.ld`. On
32-bit processors these are floating-point instructions, calls or reserved, and the model covers none of
those.

Some covered halfwords are hints, such as an addition to `x0`. The manual lets a processor use them to run
faster, but not to change a register. The model says that they change nothing.

QEMU runs 2,400 of the 16-bit calculations, 160 of each kind: `c.addi4spn`, `c.addi`, `c.li`, `c.addi16sp`,
`c.lui`, `c.srli`, `c.srai`, `c.andi`, `c.sub`, `c.xor`, `c.or`, `c.and`, `c.slli`, `c.mv` and `c.add`. Each kind is
run with every register that it can name in each place, with both values of every bit of its constant that can change,
and with its smallest and largest constant. The test compares all registers and the address of the next instruction.

QEMU runs 160 each of `c.lw`, `c.sw`, `c.lwsp` and `c.swsp`. The runs cover every register in each
place, the smallest and largest offsets, and each offset bit. They include a load into its base register,
a store of its base register, and stack stores of `x0` and `x2`. The test compares all registers,
the 16-byte memory window, the eight bytes on each side, and the next instruction address.

QEMU runs 96 each of `c.beqz`, `c.bnez`, `c.j`, `beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu` and
`jal x0` in pieces with 16-bit and 32-bit instructions. Each kind branches forward and backward;
conditional branches take both paths in each direction. The test compares the landing instruction and
all registers. Branches into the middle of an instruction are covered by direct tests, not QEMU runs.

Not checked: Sail does not run 16-bit instructions.

## Recording again

The tests read the files in `Tests/data/` and need none of the tools. To make the files again,
install the RISC-V versions of GNU binutils and GCC, and QEMU:

```sh
python3 tools/model_check.py verify    # record again and compare
python3 tools/model_check.py record    # replace the files
```

`verify-halves` and `record-halves` do the same for the 16-bit instructions only, and need nothing but
binutils.

`verify-half-runs` and `record-half-runs` do it for 16-bit calculations in `halves-execute.txt` and
loads and stores in `halves-memory.txt`, and branches in `halves-branches.txt`. Their tool versions
are in `halves-versions.txt`.

The random numbers start from a fixed value, so the same tool versions give the same files.
`Tests/data/versions.txt` names the versions.

The loads and stores are in `memory.txt`, with their own versions in `memory-versions.txt`, and
`record-memory` and `verify-memory` work on these two files alone. They were recorded with the
[xPack](https://xpack-dev-tools.github.io/) builds of
[GCC 15.2.0](https://github.com/xpack-dev-tools/riscv-none-elf-gcc-xpack/releases/tag/v15.2.0-1) and
[QEMU 9.2.4](https://github.com/xpack-dev-tools/qemu-riscv-xpack/releases/tag/v9.2.4-1), with links that give
the programs the names that the tool looks for. The tool needs Python 3.10 or newer.

To compare the same cases with the official Sail model, install its
[release](https://github.com/riscv/sail-riscv/releases/tag/0.17.1) and put
`sail_riscv_sim` on the path, alongside the RISC-V GCC and binutils:

```sh
python3 tools/model_check.py verify-sail  # run Sail and compare with both recorded files
python3 tools/model_check.py record-sail  # save results and version if all match QEMU
```

The Sail simulator runs the same generated RV32 program and records all 32 registers after
each instruction. Its 6,688 cases show no register differences from QEMU. The recorded
destination values are in `execute-sail.txt`; `lake test` compares them with the model without
needing Sail. This tests a sample of behavior. It does not prove that the models always agree.

## Planted mistakes

Run `python3 tools/plant_mistakes.py` to check the checks. It builds an isolated copy of the model
for each mistake listed in the tool, checks the unmodified model first, and reports whether the
objdump, QEMU or Sail comparison, or a direct test of the model noticed it. A build failure or a
crash is an error, not a detected mistake. The command fails if a mistake goes unnoticed. GitHub runs
all of them every week. `--only NAME` selects one mistake and can be repeated.

The RISC-V list covers all eighteen operations, 16-bit instructions, where branches lead, the special cases
of division, memory access rules, instruction fields, decoding constants, sign extension, registers,
stepping, and the return address. The Arm model list covers each supported instruction's encoding and
execution, the conditions of branches, the sign and the start of their offsets, targets outside the code and in the
middle of an instruction, operand fields including the high bit of a register number, flags, shifts, register writes, the
clearing of the lowest two bits of `sp`, the address and halves of a word loaded from behind the code, a
word outside the listed code, `align`, stepping and returns. The Arm claim list covers `align` in the
statement, in the claim file and in the written statement. The Arm decode and
execution groups run separately; the execution comparison also decodes its recorded instructions. Swapping
the operands of a commutative operation such as addition does not change its meaning and is not a mistake.
The list for [rounds of two loops](design/beyond-straight-line.md#clauses-for-a-round) changes the problems for the SAT
solver, which are not trusted: each mistake has to compile, and a lemma about the problem has to fail for it.
Nothing is planted in `Returns`, which puts the steps of a run together: it cannot be run, so it has to be
read. Finding these deliberate mistakes gives evidence that the checks exercise the affected behaviour; it
does not prove the model correct or rule out other errors.

## Armv6-M decoding

`python3 tools/arm_decode_check.py verify` compares the recorded file with GNU Arm objdump;
`record` replaces it. The record was made with GNU objdump 2.47.20260726. It gives objdump all
65,536 halfwords, each followed by a 16-bit padding instruction, and records every spelling matching
one of the forms that the model covers, which the [table of the Arm design](design/cortex-m.md#first-instructions)
marks `covered`. The padding prevents a
32-bit prefix from consuming the next candidate. The test compares operation and operands on all
recorded forms and checks that every other halfword is refused. It covers every low-register
combination, every 8-bit constant, every encoded constant shift amount, each covered high-register
comparison, `mov` and `add` with every pair of registers from r0 to r14, and `ldr` from `pc` with every low
register and every offset. It also covers `b<c>` with every
condition and offset, `b` with every offset, and `bx` with every register from r0 to r14. The record has 26,253
lines, including the reserved encodings described below.
Objdump prints `46c0` as `nop @ (mov r8, r8)`; the record keeps it as `mov r8, r8`. It writes the offset of
`ldr` in bytes, which the test divides by four. For a branch it prints the address where it leads, which the record
keeps and the test turns into the distance from the branch.

Objdump also accepts `bx` with one of its lowest three bits set, such as `4771` for `bx lr`. The model refuses these:
the [Armv6-M manual](https://developer.arm.com/documentation/ddi0419/latest), section A6.7 BX encoding T1, shows zero
in the low three bits. The record has the 98 that objdump prints with a register from r0 to r14, and the test checks
that they are refused. Objdump also accepts the 64 CMP T2 encodings with two low registers; the model refuses them as
UNPREDICTABLE. This checks decoding only, not execution, processor behavior, 32-bit instructions, or instructions
outside the selected forms.

## Armv6-M execution

`python3 tools/arm_model_check.py verify` repeats the QEMU runs; `record` replaces the
recordings. It needs GNU Arm assembler and linker and `qemu-system-arm`. Each QEMU
invocation has a 30-second limit. The recording was made with QEMU 11.2.0 and GNU
Arm binutils 2.47.20260726.

The fixed-seed sample has 208 runs each of `adds`, `subs`, `movs`, `ands`, `lsrs`, `eors`, `orrs`,
`bics` and `mvns`, of each of the five sums with a constant, and of each of the three shifts with a
constant, each of the five comparison forms, each of `lsls`, `asrs` and `rors` by a register, each of
`adcs` and `sbcs`, and each of `sxtb`, `sxth`, `uxtb`, `uxth`, `rev`, `rev16` and `revsh`. `mov`, `add` and
`add` with numbers whose sum carries each run once with every pair of registers from r0 to r14, and `nop` 16
times. With the 1,225 runs with extreme numbers below, `arm-execute.txt` holds 8,988 runs. Register shifts cover
boundary amounts, random high amount bits and register aliases.
The comparisons include all 161
covered high-register pairs, equal values, borrows, carries and signed overflow. The sums with a constant
include numbers around each constant. The shifts with a
constant include every amount, the amount 0 with the C flag set and clear, and numbers whose last bit to go
out is one and zero. Each instruction starts with all 16 flag combinations. Each pair of numbers for
`adcs` and `sbcs` is run once with C clear and once with C set; the pairs include all pairs from a list of
extreme numbers, the same register twice, and sums and differences on the edge where C changes. The
instructions that extend or reverse bytes get numbers around the sign bits of a byte and of a halfword, numbers
whose bytes differ and every single bit, half of the runs with one register as source and destination. The inputs include zero, one, the
signed and unsigned extremes, shift amounts 31, 32, 33, 255, 256 and 257, random values, and overlapping
source and destination registers. Each run gives r8 to r12 and `lr` their own values, random or extreme, and
records all fifteen registers and the four flags before and after the instruction. `sp` holds a multiple of
four before each instruction, as on every processor; the values that `mov` and `add` write to it are often not
one, so the runs check that the lowest two bits are cleared. The Lean test reads the results without QEMU or
the Arm tools.

**Runs with extreme numbers:** the five numbers are 0, 1, -1 and the smallest and largest signed numbers. Each
operation on two registers has every pair of them in two different registers, also `mvns`, `mov` and the instructions
that extend or reverse bytes, where the first register is only written. `cmp`, `add` and `mov` have the pairs once
with both registers below r8 and once with a register from r8 up. `adcs`, `sbcs` and the shifts by a register have
each run with C clear and with C set, and a shift by a register also runs with the amounts 31, 32, 33, 255 and 256.
Each operation on one register runs with each of the five numbers, and where it has a constant, with the smallest
and largest constant and 1. `movs`, which reads no register, runs with its constants alone. `lake test` asks
`decode` for every instruction, works out from that list which of these runs have to be there, and fails if one is
missing. A new instruction does not compile in the test until it says which registers and constant it reads.

256 further runs load a word with `ldr Rt, [pc, #4 * offset]`, 64 from each of the four positions of the
load behind an address that is a multiple of four: after zero, one, two and three `nop`s, so half of them
stand two bytes behind a multiple of four. Each register from r0 to r7 is loaded, with the offsets 0 to 3,
random offsets and the four largest. A branch behind the load jumps over random halfwords that hold the
word. A third of the runs end the code with the loaded word, and loads after one `nop` read the branch as the
lower half of their word. The record lists the code from the multiple of four, and the test runs the load
in it and compares all fifteen registers and the four flags.

256 further runs are for branches, in `arm-branch.txt`. Each of the 14 conditions runs with all 16 combinations of
flags, taken and not taken, and `b` runs 32 times. The offsets go forwards and backwards and include the
smallest and largest. All other halfwords around the branch are undefined instructions, so the next one faults, and
its address shows where the branch led. A branch to itself has no run, as it never ends; a direct test has it. The
test checks that every condition is there with every combination.

60 runs are for `bx`, in `arm-bx.txt`: each register from r0 to r14 with the four values of its lowest two bits,
except that `sp` always holds a multiple of four, as a processor clears these bits. The record has where an odd
address led, and that an even one entered the hard fault handler.

Two further runs exercise `bx lr`. One reaches an odd return address with its low bit cleared; the
other enters the hard fault handler for an even return address. The target in these cases is a
location in the test program, not an arbitrary address. A direct model check also verifies that bit
1 survives in a return target. QEMU and the model agree on all recorded runs. This is a sample, not
a proof, and does not test a physical processor or instructions outside the model.
