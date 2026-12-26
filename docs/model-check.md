# Checking the processor model against other tools

Every verdict is a statement about the processor model in `Matchmark/Trusted/RV32.lean`. If the
model gets an instruction wrong, verdicts about that instruction are worthless. So `lake test`
compares the model with two tools that were written by other people for other purposes:

| Question | Compared with | Cases |
|---|---|---|
| Which instruction does this word stand for? | GNU objdump | 22,000 words |
| What does the instruction do to the registers? | QEMU | 4,200 runs, 200 for each operation |

This is testing, not proof. It covers a sample of the possible words and inputs, and a mistake that
all three share would stay unseen.

## What is in the sample

- **Words:** hundreds of ordinary instructions of every kind; every combination of the `funct3` and
  `funct7` fields for the opcodes of the covered instructions and of `jalr`; words that are one bit
  away from an ordinary instruction; random words. Where objdump names an instruction that the model
  does not cover, the model has to refuse the word.
- **Runs:** the smallest and largest numbers, shifts by 31, 32 and 33, random numbers, `x0` as an
  input and as the destination, both inputs in the same register, and a destination that is also an
  input. After each run all 32 registers are compared.

The recorded QEMU runs check the registers on return, but not the return target. A direct model test
checks that odd return addresses have their low bit cleared, as required for JALR by the
[RISC-V manual](https://docs.riscv.org/reference/isa/unpriv/rv32.html). The tests also check that
`x0` reads as zero and that an ordinary step advances one instruction. Not covered: everything that
the model leaves out (memory, branches, exceptions, timing).

One difference is known and handled when recording. For some words objdump prints a shift by 32 or
more even when told that the processor has 32 bits, for example `slli x7,x7,0x24` for `02439393`.
Such shifts exist only on 64-bit processors
([RISC-V manual, RV32I](https://docs.riscv.org/reference/isa/unpriv/rv32.html)). The record says
"not covered" for them.

## Recording again

The tests read the files in `Tests/data/` and need none of the tools. To make the files again,
install the RISC-V versions of GNU binutils and GCC, and QEMU:

```sh
python3 tools/model_check.py verify    # record again and compare
python3 tools/model_check.py record    # replace the files
```

The random numbers start from a fixed value, so the same tool versions give the same files.
`Tests/data/versions.txt` names the versions.

## Planted mistakes

Run `python3 tools/plant_mistakes.py` to check the checks. It builds an isolated copy of the model
for each mistake listed in the tool, checks the unmodified model first, and reports whether the
objdump comparison, the QEMU comparison, or a direct model test noticed it. A build failure or a
crash is an error, not a detected mistake. The command fails if a mistake goes unnoticed. The full
run also runs weekly on GitHub. `--only NAME` selects one mistake and can be repeated.

The list covers all ten operations, instruction fields, decoding constants, sign extension,
registers, and stepping. Swapping the operands of a commutative operation such as addition does not
change its meaning and is not a mistake. Finding these deliberate mistakes gives evidence that the
checks exercise the affected behaviour; it does not prove the model correct or rule out other errors.
