---
title: Define call events in Lean for code that calls other functions
milestone: 5
order: 55
status: done
needs: memory-in-claims
size: medium
touches: docs/design/calls.md, docs/design/README.md, docs/roadmap.md, tasks
check: tools/check.sh links tasks
---

## Goal

Nearly every function of a real program calls others. The model covers no calls, so each of these functions
gets `unknown`. A call to a function that the claim only names is an
[event](../docs/design/README.md#events). Write the exact definitions in a design page and in Lean.
[Everyday use](../docs/roadmap.md#5-everyday-use) depends on them. The definitions give calls this meaning:

- If the code of a called function is part of the claim, the run goes through it.
- If the function is only named, the call is an event: the same function, with the same arguments and the same
  memory. After it both sides go on with the same unknown values in the registers and the memory that the
  function may change.
- Scratch memory can differ between the two sides. So the claim names the scratch memory that the function uses:
  arguments on the stack, counted from the stack pointer of each side, and a number of bytes behind a pointer, as
  when a call gets the address of a local variable. These bytes belong to the event, and the function may change
  them.
- Such a pointer has the same value on both sides, because the function can also use the address itself. If the
  values differ, the answer is `unknown`. A claim can say that the function uses the address only to reach the bytes
  behind it. Then the two addresses can differ, and the answer lists this as a condition.
- If an address that is calculated from the stack pointer is an argument, or is stored outside of scratch memory, the
  claim has to name the bytes behind it. Otherwise the answer is `unknown`, and the reason names the call.
- The function can overwrite its arguments on the stack and everything below the stack pointer. What is there
  after the call is unknown, and can differ between the sides. Other scratch memory stays as it is.
- At the start and at each call the stack pointer is a multiple of 16 on RISC-V and of 8 on Arm, as their calling
  conventions (the rules for how functions use registers and the stack) demand.
- Both sides have to produce the same events in the same order, whatever comes back from each, and end with
  the same results.
- Functions are matched by name, not by address, because the same function is usually at another place in the
  new build. A call into a shared library is such a call.
- The answer lists each named function as a condition: it returns, keeps the registers that the calling
  convention protects, and uses no other scratch memory of its caller.

## Done when

- `docs/design/calls.md` gives the exact definitions for both cases. It says how a claim names a function and
  finds it in each build, what counts as its arguments, what it may change, and how the answer lists the
  conditions.
- The definitions compile in Lean next to the [statement](../Matchmark/Trusted/Claim.lean), without changing
  it.
- They give the expected answer for three small pairs: `equivalent` for the same calls with other calculations
  around them, `different` for two calls in the other order where the first one changes what the second one
  reads, and `different` for a call that is left out.
- None of these pairs can get `equivalent`: another number in a local variable whose address the call gets; another
  number in an argument on the stack; a load of such a variable that moves from behind the call to before it; a
  value that is kept below the stack pointer during the call; a stack pointer that is not aligned at the call.
- New tasks cut the work into pieces for one sitting each.

## Notes

`equivalent` says that both sides return. For a function that is only named, the condition above says that it
returns. A function that never returns, such as `abort`, does not meet it. A function that calls itself is
treated like any other: the run goes through it, or the call is an event.

Up to eight registers hold arguments on
[RISC-V](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-cc.adoc), up to four on
[Arm](https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst). The others are on the stack. A called
function can also read `gp` and `tp` on RISC-V, and `r9` on Arm where the platform gives it a role, so these registers
belong to the event.

Others treat calls to the same function as one unknown function with the same result for the same arguments:
[regression verification](https://doi.org/10.1002/stvr.1472) and
[SymDiff](https://github.com/boogie-org/symdiff), both for source code or an intermediate language.
