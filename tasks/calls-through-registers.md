---
title: Define calls through registers and far calls in Lean
milestone: 5
order: 67
status: open
needs: meaning-of-calls
size: medium
touches: Matchmark/Trusted/Calls.lean, Matchmark/Prove/Calls.lean, Tests/Calls.lean, docs/design/calls.md
check: tools/check.sh
---

## Goal

Code calls function pointers, and functions that are far away, through a register: `jalr`, often after an `auipc`, which
adds a number to the address of the instruction. The definitions for calls give both a meaning.

## Done when

- `auipc` gives a number that belongs to the side, because the code is at another address on each side.
- A `jalr` to the first byte of a function that the claim names is a call of it.
- A `jalr` to an address that comes from an argument or from memory is an event with this address. Both sides have to
  call the same address, and the answer takes for granted that the same function is there.
- `Tests/Calls.lean` proves the expected answers for a far call that becomes a near one, for a function pointer in an
  argument, and for two different function pointers.
- The design page describes these calls, and which function pointers the definitions do not cover.

## Notes

The [RISC-V manual](https://docs.riscv.org/reference/isa/unpriv/rv32.html) has both instructions. An assembler writes a
far `call g` as an `auipc` and a `jalr` through the same register, and a linker makes a `jal` of the two if `g` is near
enough. So the same source code can have either form in two builds.

[`auipc-addresses`](auipc-addresses.md) adds `auipc` to the model for the addresses of variables that moved.
