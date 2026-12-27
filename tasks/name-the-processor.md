---
title: Say which processor an ELF file is for
milestone: 6
order: 10
status: done
needs:
size: small
touches: Matchmark/Elf.lean, Tests/Elf.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

`matchmark claim` reads functions from RISC-V files with 32 bits. About any other file it only says "ELF is not
32-bit" or "ELF is not RISC-V". Somebody who tries Matchmark on a program of their own should learn at once that
their processor is not there yet, and [how it could come](../docs/adding-a-processor.md).

## Done when

- The message names the processor, for example "this file is for AArch64 (ELF machine 183)". It knows every
  processor that the [roadmap](../docs/roadmap.md) names. For any other it gives the number.
- It says which processors `matchmark claim` can read today, and has the address of
  [the guide for adding one](../docs/adding-a-processor.md) on GitHub.
- The same goes for files with 64 bits, and for those that store the highest byte of a number first.
- Tests check the message for each of these kinds. They can change a few bytes of a file in `Tests/data/`, as
  the tests in `Tests/Elf.lean` do now.

## Notes

The number is the field `e_machine` in the [header](https://www.sco.com/developers/gabi/latest/ch4.eheader.html).
There is a [public list](https://gabi.xinuos.com/elf/a-emachine.html) of the numbers. No verdict rests on
`Matchmark/Elf.lean`, so this needs no second reading.

People find this task through [issue 71](https://github.com/Runitupshawty/matchmark/issues/71). Write `Closes #71`
in the pull request.
