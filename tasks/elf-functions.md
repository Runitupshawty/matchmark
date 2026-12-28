---
title: Make a claim from two compiled programs
milestone: 5
order: 10
status: done
needs:
size: medium
touches: Matchmark/Elf.lean, Matchmark/Cli.lean, Tests/Elf.lean, Tests/Main.lean, docs/claim-file.md, README.md
check: tools/check.sh
---

## Goal

Nobody should have to cut the machine code out of a compiled file by hand. Add a command that takes a function
by its name out of two ELF files, the usual format of compiled programs, and writes a
[claim file](../docs/claim-file.md).

## Done when

- `matchmark claim old.elf new.elf --function average` prints a claim file with the code of both, and
  `matchmark compare` can use it.
- It works for object files and linked programs, 32 bits, lowest byte first, RISC-V. Everything else is an
  error that says what is wrong: another processor, no such function, two functions with this name, a
  function without a size, code that still has to be changed by the linker.
- Damaged files give an error and never a crash. A test cuts a file at every length and changes single bytes.
- The words are the same as those that `objdump` prints for the functions of all examples in C.

## Notes

This is not part of what a verdict rests on: the claim file has the machine code itself, and that is what
the verdict is about. So `Matchmark/Elf.lean` does not belong into `Matchmark/Trusted/`.

The format is described in the
[ELF specification](https://refspecs.linuxfoundation.org/elf/gabi4+/contents.html). Needed are the header,
the section headers, the symbol table and its strings, and the relocations.
