---
title: Make claims about functions with calls from compiled files
milestone: 5
order: 63
status: done
needs: calls-in-claim-files
size: medium
touches: Matchmark/ElfClaim.lean, Matchmark/Builds.lean, docs/claim-file.md, Tests/Elf.lean, Tests/Builds.lean
check: tools/check.sh
---

## Goal

`matchmark claim OLD.elf NEW.elf --function NAME` writes a claim for a function that calls others. The addresses in the
calls lead to the names of the functions, and the code shows which registers they read.

## Done when

- A function that both programs have becomes a named function. One that only one of them has becomes a part of the claim
  with its code, and so do the functions that only this one calls.
- Arguments and results are found as [the design](../docs/design/calls.md#how-a-claim-names-a-function) says. Tests
  cover a function without arguments, one with nine, one whose code the file does not have, and one whose result nobody
  reads.
- A call to an address where no function begins is refused, and the message has the address of the call.
- `matchmark builds` lists functions with calls like the others.

## Notes

The claim file is what an answer is about, and `Matchmark/Elf.lean` only proposes it. A user can add what the code does
not tell, such as the memory behind a pointer into the stack.

The examples `call-too-many` and `read-before-call` have claims of format 3 that were written by hand for two linked
programs: `tools/examples.py rebuild` links each side with `riscv64-elf-ld` and `--defsym` for each named function.
`matchmark claim` on the same two programs should write the same descriptions.
