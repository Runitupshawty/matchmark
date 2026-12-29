---
title: Find variables that moved in two compiled programs
milestone: 5
order: 79
status: open
needs: variables-in-claim-files, calls-from-elf
size: medium
touches: Matchmark/Elf.lean, Matchmark/Cli.lean, docs/claim-file.md, Tests/Elf.lean
check: tools/check.sh
---

## Goal

`matchmark claim OLD.elf NEW.elf --function NAME` names the variables, constants and functions that the code uses,
with their addresses in each program, as [the design](../docs/design/moved-variables.md#the-claim) says.

## Done when

- Each object in the symbol tables of both files with the same name and size becomes a variable, with the kind
  `data` for a writable section, `constant` for a read-only one and `code` for a function.
- `gp` gets the value of `__global_pointer$` in each file, when both have it.
- With relocations from `--emit-relocs`, a word in a variable that holds an address is named in its `addresses`.
  Without them none is named, and the claim says so.
- An object that only one file has, or that has another size in each, is left out, and the message names it.
- Tests cover a counter that moved, a table of constants, a function whose address is stored in a variable, a
  variable that is reached through `gp`, and a variable that grew.

## Notes

Static variables in two files can have the same name. The symbol table has the file of each, and such a name is
refused unless both programs have it in the same file.
