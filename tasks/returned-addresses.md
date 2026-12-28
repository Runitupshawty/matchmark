---
title: Cover functions that return an address in the stack
milestone: 5
order: 71
status: open
needs: limits-of-calls
size: small
touches: Matchmark/Trusted/Calls.lean, docs/design/calls.md, Tests/Calls.lean
check: tools/check.sh
---

## Goal

`memcpy` returns the address that it got, and compilers use this. If the address is in the stack of the caller, it is
another number on each side, so the definitions for calls do not cover it. A claim can say that a function returns one
of its arguments.

## Done when

- A named function can have a result register that is the value of an argument register at the call, on each side.
- `Tests/Calls.lean` proves `equivalent` for a function that copies ten bytes into a local array with `memcpy` and goes
  on with the returned address on one side only, and `different` for one that goes on with the address of another array.
- The answer lists what is taken for granted about the result.

## Notes

The C library has several such functions: [`memcpy`](https://en.cppreference.com/w/c/string/byte/memcpy), `memset`,
`memmove`, `strcpy`. A compiler writes calls of `memcpy` and `memset` on its own, for a `struct` that is copied and for
an array that begins with zeros.
