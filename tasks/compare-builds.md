---
title: Compare all functions of two builds
milestone: 5
order: 84
status: open
needs: elf-compressed
size: medium
touches: Matchmark/Elf.lean, Matchmark/Builds.lean, Matchmark/Cli.lean, Tests/Elf.lean, Tests/Cli.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

A user comparing two compiled programs can list the functions that are unchanged, changed, missing or not covered. [The roadmap](../docs/roadmap.md) describes whole-program comparison.

## Done when

- `matchmark builds OLD.elf NEW.elf` lists sized functions in name order as only in old, only in new, same code, same words but not covered, changed, duplicate or unreadable.
- A duplicated name is listed as duplicate and is not compared; one unreadable function does not stop the list.
- Same code requires equal words, every instruction covered, and every branch or jump staying inside the function. Equal words that fail these checks are listed as same words but not covered.
- Same code is not called `equivalent`: no proof was made.
- The command exits 2 for a duplicate, unreadable or uncovered function or one present on only one side; otherwise it exits 0. Invalid ELF files produce an error.
- Tests include duplicate names, one unreadable function beside a readable one, and equal words containing `auipc`, a call or an outgoing jump; existing `claim` tests keep their answers.

## Notes

`Matchmark/Elf.lean` has `functions`, `select` and `claim`: `functions` takes one wanted name and stops at the first unreadable function. Extend enumeration to preserve per-function failures, after `elf-compressed` lands. Address-dependent instructions and outgoing control flow can mean something else at another address despite equal words. Put whole-build work in `Matchmark/Builds.lean` beside `Elf.lean`; keep `Cli.lean` short because its verdict-handling lines require an independent reading. `elf-functions` supplies the reader; kept proofs, Markdown and memory proofs are not needed to start the listing.
