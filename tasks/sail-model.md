---
title: Compare the processor model with the official RISC-V model
milestone: 2
order: 90
status: open
needs:
size: medium
touches: tools/model_check.py, Tests/ModelCheck.lean, Tests/data, docs/model-check.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

RISC-V International has a [formal model of the processor](https://github.com/riscv/sail-riscv), written in
the language Sail. Use it as a third opinion about Matchmark's model, next to objdump and QEMU.

## Done when

- The recorded cases of `Tests/data/execute.txt` were also run on the official model, and
  `Tests/data/versions.txt` names its version.
- `tools/model_check.py` can do this again, and says clearly if the official model is not installed.
- Every difference is explained in `docs/model-check.md`, or there is none.

## Notes

The project's releases have ready-made simulators, so building Sail is probably not necessary. The
simulator runs an ELF file and can print what each instruction wrote.

Only the recorded results go into the repository. `lake test` must not need the simulator.
