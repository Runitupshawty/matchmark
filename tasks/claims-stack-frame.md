---
title: Name the stack frame in claims from compiled files
milestone: 5
order: 88
status: open
needs: builds-claims
size: medium
touches: Matchmark/Elf.lean, Matchmark/Builds.lean, docs/claim-file.md, Tests/Elf.lean, Tests/Cli.lean
check: tools/check.sh
---

## Goal

A compiled function keeps registers in a stack frame below `sp`. The claims of `matchmark claim` and `matchmark
builds` name no memory, so such a function gets `unknown`. The claims should name the frame, when the code shows how
large it is.

## Done when

- A claim whose code lowers `sp` by a constant names that many bytes below `sp` as memory that is not compared, and
  takes `sp` to be a multiple of 16, as the
  [calling convention](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-cc.adoc#integer-calling-convention)
  says. `matchmark show` and the answers list both.
- A claim for code that does not move `sp` is the same as without this.
- A test has a function that stores above its frame, and one whose frames differ in size between the two sides.
- Rules given with `--rules` still replace these fields.
- [The documentation of claims from compiled files](../docs/claim-file.md#from-compiled-functions) says what the claim
  takes for granted.

## Notes

In [the trial with LK](../docs/firmware-trial.md), `isblank`, `iscntrl`, `isxdigit`, `copysign` and
`fdt_header_size_` got `unknown` with the reason `instruction 2 of the left code, 00812423, uses memory, and the claim
names none`. With 16 bytes of stack named by hand, all five are `equivalent`. 1881 of the 1889 changed functions use
the stack; most of them also have calls or use other memory.
