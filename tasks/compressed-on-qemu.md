---
title: Run the 16-bit calculations of RISC-V on QEMU
milestone: 5
order: 81
status: done
needs: compressed-instructions
size: small
touches: tools/model_check.py, Tests/ModelCheck.lean, Tests/data, docs/model-check.md
check: tools/check.sh
---

## Goal

The model reads a 16-bit instruction as the 32-bit one that it stands for. [The check](../docs/model-check.md)
compares this with objdump and with the GNU assembler. Only a run on another tool shows that the next
instruction starts two bytes later. This task adds such runs for calculations.
[Loads and stores](compressed-memory-on-qemu.md) and [branches](compressed-branches-on-qemu.md) build on it.

## Done when

- `python3 tools/model_check.py verify-half-runs` runs each of the 15 calculations at least 128 times on QEMU
  and compares with `Tests/data/halves-execute.txt`. `record-half-runs` writes that file, and `record` and
  `verify` include it. Every other recorded file stays as it is, byte for byte.
- The tool stops with an error if a register changes that is not the destination, or if the run does not go on
  exactly two bytes after the instruction.
- `lake test` compares the model with the record, which instruction comes next and all 32 registers, and needs
  neither QEMU nor the RISC-V tools.
- `docs/model-check.md` says how many runs there are, and which 16-bit instructions have none.
- At least three of the planted mistakes whose name starts with `compressed` are noticed by the new runs alone.

## Notes

The calculations, under the names that objdump prints: `c.addi4spn`, `c.addi`, `c.li`, `c.addi16sp`, `c.lui`,
`c.srli`, `c.srai`, `c.andi`, `c.sub`, `c.xor`, `c.or`, `c.and`, `c.slli`, `c.mv` and `c.add`.
`Tests/data/halves.txt` lists the covered halfwords with what each stands for. 12,440 of them are calculations,
so the cases can be chosen from it. Take the numbers and the choices of registers that `cases` in
`tools/model_check.py` takes, and the smallest and largest constant of each kind.

A way that works: for each run, set all registers, write the instruction as `.2byte`, and put `c.ebreak`
(`.2byte 0x9002`) after it. There the processor stops and goes to the address in `mtvec`. The code at that
address saves all registers, `mcause`, which is 3 for `c.ebreak`, and `mepc`, the address of the instruction
that stopped it. Build the program for `rv32imc_zicsr` with `.option norvc`, so that the assembler shortens
nothing by itself. QEMU goes through about 2,000 such runs in a second.
