---
title: Run the 16-bit instructions of RISC-V on QEMU
milestone: 5
order: 81
status: open
needs: compressed-instructions
size: small
touches: tools/model_check.py, Tests/ModelCheck.lean, Tests/data, tools/plant_mistakes.py, docs/model-check.md
check: tools/check.sh
---

## Goal

The model reads a 16-bit instruction as the 32-bit one that it stands for. [The check](../docs/model-check.md)
compares this with objdump and with the GNU assembler, but no 16-bit instruction was ever run on another
tool. A run would also show two things that no list of names can: that the next instruction starts two bytes
later, and where a branch leads in code of both sizes.

## Done when

- `python3 tools/model_check.py` runs every kind of 16-bit instruction that the model covers on QEMU, with the
  numbers and registers that the 32-bit runs use, and records the registers afterwards.
- It also runs branches and jumps, forward and backward, over code of both sizes, and records which way was
  taken.
- `lake test` compares the model with the record and needs neither tool.
- Running the tool again gives the same files, and `docs/model-check.md` says how many runs there are.
- At least three of the planted mistakes whose name starts with `compressed` are noticed by the new runs, and
  one mistake in the size of a 16-bit instruction.

## Notes

`cases`, `program` and `execute` in `tools/model_check.py` do this for 32-bit instructions, `branch_cases`,
`branch_program` and `execute_branches` for branches. `Tests/data/halves.txt` lists the covered halfwords with
what each stands for, so the cases can be chosen from it. The program for QEMU has to be built for `rv32imc`,
and the assembler must not shorten or replace anything by itself: write the instructions as `.2byte` and
`.4byte`.

`c.lwsp`, `c.swsp` and `c.addi16sp` use the stack pointer, so the program cannot use it for anything else
around them. The same runs on Sail are welcome, but not needed.

The existing halfword record stores the expansion, not the compressed mnemonic. A run sampler needs to
classify the encodings separately so that, for example, `c.li` and `c.addi` are counted independently.
For mixed-size branches, compare the trap's `mepc` with a separately computed list of byte starts; a target
in the second half of a word must be recorded as a processor landing but refused by the model.
