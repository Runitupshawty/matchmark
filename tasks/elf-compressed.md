---
title: Read functions with 16-bit instructions from ELF files
milestone: 5
order: 82
status: open
needs: compressed-instructions, elf-functions
size: small
touches: Matchmark/Elf.lean, Matchmark/Cli.lean, Tests/Elf.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

`matchmark claim` should take files with 16-bit instructions. Nearly all firmware has them, and
[claim files](../docs/claim-file.md) can hold them. Without this, the command refuses every file whose header
says that it uses the [C extension](https://docs.riscv.org/reference/isa/unpriv/c-st-ext.html).

## Done when

- `matchmark claim` takes files with 16-bit instructions and writes a claim for `rv32ic`.
- The code is split into instructions by the same function that reads a binary file, `ClaimFile.split`.
- A function that ends in the middle of an instruction, or starts at an odd address, is an error.
- A test compiles or records a file with both sizes and compares its claim with what `objdump` prints.

## Notes

`Matchmark/Elf.lean` refuses these files where it looks at the flags in the header. It reads code in steps of
four bytes, and relocations are compared with that code. Both need to know about the smaller step.
