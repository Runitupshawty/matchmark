---
title: Compare all functions of two builds
milestone: 5
order: 60
status: open
needs: elf-functions, keep-answers, markdown-report, prove-memory
size: medium
touches: Matchmark/Cli.lean, Matchmark/Elf.lean, Tests/Cli.lean, docs, tasks
check: tools/check.sh
---

## Goal

After an update of the compiler or a change of its options, one question is: which functions changed, and do
they still do the same? Add a command that goes through all functions of two ELF files.

## Done when

- `matchmark builds old.elf new.elf` lists the functions that only one side has, those with the same code, and
  the answer for each of the others.
- Rules for registers and memory that hold for all functions are in one file, and single functions can have
  their own.
- Functions with the same code but different addresses in it are not called the same without a proof.
- The answers can be written as Markdown and as JSON.
- It was tried on two builds of a real open-source firmware, and the pull request says how many functions got a
  verdict, and why the others did not.

## Notes

The last point decides what to work on next. Write tasks for the most frequent reasons.
