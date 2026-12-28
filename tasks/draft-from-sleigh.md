---
title: Compare the RV32I model with Ghidra's description
milestone: 6
order: 30
status: open
needs:
size: medium
touches: docs/research, tasks
check: tools/check.sh links tasks
---

## Goal

Ghidra describes [many processors](https://github.com/NationalSecurityAgency/ghidra/tree/master/Ghidra/Processors)
in a language called [SLEIGH](https://ghidra.re/ghidra_docs/languages/html/sleigh). Such a description is one of
the things that a processor model can be compared with. Compare the RV32I model with Ghidra's description of
RV32I, on inputs whose right answers are recorded, and write down how such a comparison is done.

## Done when

- `docs/research/sleigh.md` says what the files contain, which licence they and the programs that read them have,
  and which processors of the [roadmap](../docs/roadmap.md) they cover.
- The ten arithmetic instructions of RV32I (`add`, `sub`, `sll`, `slt`, `sltu`, `xor`, `srl`, `sra`, `or` and
  `and`) are run from the description, with the inputs in `Tests/data/execute.txt`. The page has the number of
  runs, each disagreement, and the commands to repeat it.
- It says how such a comparison is run for a processor that QEMU does not run, such as PowerPC VLE.
- It says which mistakes others found in these files, with links.

## Notes

A description in SLEIGH is never the authority: models are written from the processor's manual, and no program
translates one from these files. Others compared SLEIGH with real processors and
[found 125 mistakes](https://www.usenix.org/conference/usenixsecurity26/presentation/chesser).
[pypcode](https://github.com/angr/pypcode) reads the files from Python, which may save a lot of work.
