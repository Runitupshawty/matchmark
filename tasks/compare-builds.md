---
title: Add a command that lists which functions of two builds differ
milestone: 5
order: 84
status: done
needs: elf-compressed
size: medium
touches: Matchmark/Elf.lean, Matchmark/Builds.lean, Matchmark/Cli.lean, Tests/Elf.lean, Tests/Cli.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

A user comparing two compiled programs can list the functions that are unchanged, changed, missing or not
covered, and see whether the data differs. [Everyday use](../docs/roadmap.md#5-everyday-use) has the comparison
of whole programs.

## Done when

- `matchmark builds OLD.elf NEW.elf` lists sized functions in name order as only in old, only in new, same
  code, same words but not covered, changed, duplicate or unreadable.
- A duplicated name is listed as duplicate and is not compared; one unreadable function does not stop the
  list.
- Same code requires equal words, every instruction covered, and every branch or jump staying inside the
  function. Equal words that fail these checks are listed as same words but not covered. Same code is not
  called `equivalent`: no proof was made.
- The list ends with `data differs` if the data that is loaded with the two programs is not the same: the
  bytes, or the name, address or size of a variable. `docs/claim-file.md` says what this can mean: a changed
  number in a table, another variable at an address that the code uses, or data that only moved.
- The exit code is 0 only if both files have the same functions with the same code and the same data, 3 with an
  error if a file cannot be read, and 2 in every other case, so a changed function never looks like a proof.
- Tests include duplicate names, one unreadable function beside a readable one, equal words containing
  `auipc`, a call or an outgoing jump, and two files with the same code and one changed number in a table;
  existing `claim` tests keep their answers.

## Notes

`functions` in `Matchmark/Elf.lean` takes one wanted name and stops at the first problem. A list needs an
entry for every function, with its code or the reason why it cannot be read.

`auipc`, calls and jumps out of the function depend on where the function lies, so equal words can mean
something else at another address.

Equal words can also use other data: a table in which a number changed, or another variable at the address of the
old one. [objdiff][], which shows where two object files differ, can also compare the data behind a reference to a
variable, but does not by default.

Data means the sections that are loaded and hold no code, with their bytes if they have any, and the symbols of type
`OBJECT`. `Section` in `Matchmark/Elf.lean` has no flags. `readSection` has to read them: they are
[bytes 8 to 11 of a section header](https://refspecs.linuxfoundation.org/elf/gabi4+/ch4.sheader.html), where 2
stands for loaded and 4 for code.

GCC adds a number to some names, such as `f.constprop.0` and `state.1234`, and
[another build can have another number][numbers]. The list shows such names as they are, as only in old and only
in new.

Put the work on whole builds in `Matchmark/Builds.lean` beside `Elf.lean`; no verdict rests on either.
`Cli.lean` is trusted and needs an independent reading, so it gets as few lines as possible.

[objdiff]: https://github.com/encounter/objdiff/blob/9aeec9cbab1a056ade7dc1f1625aacc41b0f8511/objdiff-core/src/diff/code.rs#L292-L350
[numbers]: https://github.com/encounter/objdiff/blob/9aeec9cbab1a056ade7dc1f1625aacc41b0f8511/objdiff-core/src/obj/read.rs#L82-L88
