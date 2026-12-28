---
title: Define code whose global variables moved to other addresses
milestone: 5
order: 68
status: open
needs: meaning-of-calls
size: medium
touches: docs/design/moved-variables.md, docs/design/README.md, tasks
check: tools/check.sh links tasks
---

## Goal

A changed program often has its global variables and functions at other addresses. Then the same source code reads
another address on each side, and a claim about it gets `unknown` or `different`. A claim can say that two addresses
belong to the same variable. Write the definitions in a design page and in Lean.

## Done when

- `docs/design/moved-variables.md` says how a claim names a variable, its address on each side and its size, and what is
  the same on both sides: the bytes of the variable, and how it is read and written.
- It says what holds for numbers that are addresses themselves, such as a pointer to a variable in a register or in
  memory, and for calculations with them.
- The definitions compile in Lean next to `Matchmark/Trusted/Claim.lean` and fit those for
  [calls](../docs/design/calls.md), where memory outside of the stacks belongs to both sides.
- They give the expected answer for a counter that moved, for two variables that changed places, for a loop over an
  array that moved, and for code that reads one byte behind a variable.
- New tasks cut the rest of the work into pieces for one sitting each, with the part that finds the variables in the
  symbol tables of two compiled programs.

## Notes

Compiled code gets the address of a variable from `lui`, from `auipc`, or from `gp` plus a number. With the option
[`--emit-relocs`](https://sourceware.org/binutils/docs/ld/Options.html) a linker keeps the list of all places in the
code that hold an address.
