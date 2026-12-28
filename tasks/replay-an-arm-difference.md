---
title: Write a test program that shows a difference on Arm
milestone: 5
order: 91
status: open
needs: replay-a-difference
size: small
touches: Matchmark/TestProgram.lean, Tests, tools, docs/certificate.md
check: tools/check.sh
---

## Goal

`matchmark test-program` writes a program that shows a difference between two pieces of RISC-V code. Somebody with
firmware for a Cortex-M0 needs the same for Arm.

## Done when

- `matchmark test-program FOLDER` works for a `different` certificate about Armv6-M code. The program sets the
  registers and the four flags to the input, runs both pieces of code, and prints each compared register that ends with
  two different values, and each such flag if the claim compares flags.
- Built with the GNU assembler and linker for Arm and run on QEMU's `microbit`, the program prints the same lines about
  the differences as `matchmark recheck`. The script in `tools/` checks this for each Arm example that is `different`.
- In the program, both pieces of code start at a multiple of four, so code that loads a constant from behind itself
  reads the same word as in the model.
- There is no program for an input with an `sp` that is not a multiple of four, because the processor always clears the
  lowest two bits of `sp`. The message says so.
- `docs/certificate.md` has the commands that build and run the program.

## Notes

`program` in `tools/arm_model_check.py` writes assembler that runs halfwords on `qemu-system-arm -M microbit` and stores
what they leave in a file on the host with semihosting. From a case it sets only r0 to r7 and the flags. r8 to r12 and
`lr` get fixed values, and `sp` is not set.

A `b` to the program's own code takes the place of `bx lr`. It has the same length, so constants behind the code stay
where they are, and `lr` can start with the value of the input. Instructions with
[high registers](arm-high-registers.md) can change `lr`, and with it the return address, which is `lr` with bit 0
cleared. If the two return addresses differ, the program prints them, as `matchmark recheck` does.

An interrupt between the two pieces of code would use the `sp` of the input, so the program keeps interrupts off.
