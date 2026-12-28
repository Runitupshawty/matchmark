---
title: Read the name of the processor from a compiled file
milestone: 5
order: 85
status: open
needs: elf-compressed
size: small
touches: Matchmark/Elf.lean, Tests/Elf.lean, Tests/data, docs/claim-file.md
check: tools/check.sh
---

## Goal

Code that multiplies or divides gets a verdict only if the claim names a processor that can,
[`"rv32im"` or `"rv32imc"`](../docs/claim-file.md#processors-that-multiply-and-divide). `matchmark claim` never
writes these two, so somebody has to change the file by hand. Compilers say in every file for which processor
they made it, in the section `.riscv.attributes`
([description](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-elf.adoc#attributes)).

## Done when

- `matchmark claim` writes the smallest of the four RISC-V names that covers both files: with `m` if one of
  them names the extension `m` or `zmmul`, and with `c` if one of them has the bit for 16-bit instructions in
  its header.
- Other extensions in the section, such as `a` or `zicsr`, change nothing. Their instructions have no verdict, as
  before.
- A file without the section is read as before. A damaged section is an error that says so.
- Tests in `Tests/Elf.lean` have files for `rv32im` and `rv32imac`, a claim from two files with different names,
  and every cut and every changed bit of the section.
- Two compiled functions that multiply go through `matchmark claim` and `matchmark compare` without a change by
  hand, and the reason for a missing verdict is not the processor.

## Notes

The section has the kind `0x70000003`. With GCC 16.2.0 and `-march=rv32imc` it holds the letter `A`; a length in
four bytes; the text `riscv` and a zero; the number 1, which means "for the whole file"; a length in four
bytes; and then pairs of a number and a value. The numbers are in
[ULEB128](https://en.wikipedia.org/wiki/LEB128). The value after an odd number is a text that ends with a zero,
and after an even one it is a number again. The value after 5 is the name of the processor, here
`rv32i2p1_m2p0_c2p0_zmmul1p0_zca1p0`: extensions with their versions, divided by `_`.

`riscv64-elf-readelf -A FILE` prints the section, and `-x .riscv.attributes` its bytes.
