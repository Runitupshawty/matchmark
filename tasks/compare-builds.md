---
title: Add a command that lists which functions of two builds differ
milestone: 5
order: 84
status: open
needs: elf-compressed
size: medium
touches: Matchmark/Elf.lean, Matchmark/Builds.lean, Matchmark/Cli.lean, Tests/Elf.lean, Tests/Cli.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

A user comparing two compiled programs can list the functions that are unchanged, changed, missing or not
covered. [Everyday use](../docs/roadmap.md#5-everyday-use) has the comparison of whole programs.

## Done when

- `matchmark builds OLD.elf NEW.elf` lists sized functions in name order as only in old, only in new, same
  code, same words but not covered, changed, duplicate or unreadable.
- A duplicated name is listed as duplicate and is not compared; one unreadable function does not stop the
  list.
- Same code requires equal words, every instruction covered, and every branch or jump staying inside the
  function. Equal words that fail these checks are listed as same words but not covered.
- Same code is not called `equivalent`: no proof was made.
- The exit code is 0 only if both files have the same functions with the same code, 3 with an error if a
  file cannot be read, and 2 in every other case, so a changed function never looks like a proof.
- Tests include duplicate names, one unreadable function beside a readable one, and equal words containing
  `auipc`, a call or an outgoing jump; existing `claim` tests keep their answers.

## Notes

`functions` in `Matchmark/Elf.lean` takes one wanted name and stops at the first problem. A list needs an
entry for every function, with its code or the reason why it cannot be read.

`auipc`, calls and jumps out of the function depend on where the function lies, so equal words can mean
something else at another address.

Put the work on whole builds in `Matchmark/Builds.lean` beside `Elf.lean`; no verdict rests on either.
`Cli.lean` is trusted and needs an independent reading, so it gets as few lines as possible.
