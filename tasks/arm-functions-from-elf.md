---
title: Make claims from compiled Armv6-M functions
milestone: 5
order: 96
status: open
needs: processor-from-elf, arm-load-constants
size: medium
touches: Matchmark/Elf.lean, Tests/Elf.lean, Tests/data, docs/claim-file.md, docs/adding-a-processor.md, README.md
check: tools/check.sh
---

## Goal

`matchmark claim` takes a function out of two compiled RISC-V files and writes the claim that compares them. Somebody
with firmware for a Cortex-M0 has to copy the halfwords out of a listing by hand. The command should read these files
too.

## Done when

- `matchmark claim` reads 32-bit files for Arm whose attributes say Armv6-M or Armv6S-M. The claim has all halfwords of
  the function, also those of the constants behind the code.
- The claim has the condition that bit 0 of `lr` is one, and it lets r1, r2, r3, r12 and `lr` differ, as for a function
  with one 32-bit result. It has `"align": 4` if both functions start at a multiple of four.
- Two functions that `arm-none-eabi-gcc -mcpu=cortex-m0 -mthumb` compiled, one of them with a constant behind its code,
  go through `matchmark claim` and `matchmark compare` without a change by hand.
- The command stops with a reason for a file for another Arm processor, for a function that is not Thumb code, for code
  that needs relocation, and for two files for different processors.
- `Tests/Elf.lean` has these cases, and a file that is cut off at any place never leads to a claim.
- [The part about compiled functions](../docs/claim-file.md#from-compiled-functions) covers both processors. The README
  and [the guide for adding a processor](../docs/adding-a-processor.md) do not say that `claim` reads RISC-V only.

## Notes

The processor is number 6 (`Tag_CPU_arch`) in the section `.ARM.attributes`: 11 is Armv6-M and 12 is Armv6S-M
([list](https://github.com/ARM-software/abi-aa/blob/main/addenda32/addenda32.rst)). Its bytes have the form that
[processor-from-elf](processor-from-elf.md) describes for RISC-V, with `aeabi` in place of `riscv`. Which values are
texts differs: tags 4 and 5 have a text, tag 32 has a number and then a text, and the other tags below 32 have a
number. Above 32, an odd tag has a text and an even one a number. Subsections with another name are skipped.

The lowest bit of a function symbol's value is one for Thumb code and does not belong to the address. The symbols `$t`
and `$d` mark where code and data begin
([rules](https://github.com/ARM-software/abi-aa/blob/main/aaelf32/aaelf32.rst#mapping-symbols)). In a file that is not
linked, a function starts at a multiple of four only if its section is aligned to four bytes and its place in the
section is a multiple of four.
