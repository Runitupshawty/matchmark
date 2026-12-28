---
title: Write a test program that shows a difference on RISC-V
milestone: 5
order: 90
status: open
needs:
size: medium
touches: Matchmark/TestProgram.lean, Matchmark/Prove/Different.lean, Matchmark/Cli.lean, Tests, tools, docs/certificate.md
check: tools/check.sh
---

## Goal

`different` comes with register values that show the difference. Somebody who repairs the code wants to see it happen
in an emulator, on a board or in a debugger, and has to write a program for that by hand. Matchmark should write this
program from the [certificate](../docs/certificate.md).

## Done when

- `matchmark test-program FOLDER` reads a certificate for `different` about RISC-V code and writes an assembler program
  to standard output. The program sets the registers to the input, runs the left code and the right code as the
  instruction words in the claim, and prints each compared register that ends with two different values.
- Built with the GNU assembler and linker and run on QEMU, the program prints the same lines about the differences as
  `matchmark recheck`. A script in `tools/` checks this for each RISC-V example that is `different`.
- For an `equivalent` certificate, for Arm code, for code with a load or a store, and for code that uses `ra` for
  anything but its return there is no program. The command ends with exit code 3 and says which of these it is.
- The help text says that the command does not check the proof. The answers of `compare` and `recheck` stay the same.
- `docs/certificate.md` has the commands that build and run the program. It also says to check the certificate with
  `matchmark recheck` first. If `recheck` accepts it and the program shows no difference, the processor or emulator does
  not do what the model says, or the program is wrong, and an issue should report that.

## Notes

`certificate.json` has the input, and all registers that it does not name are 0. `claim.json` has the code.

The program needs `ra` for its own return, so it cannot show what depends on the value of `ra`. `written` and `reads`
in `Matchmark/Prove/Different.lean` give the registers of an instruction. Both are private, so make them public there.

`program` in `tools/model_check.py` sets all registers, runs an instruction and stores all 32 registers, with `mscratch`
as the place for the one that it needs itself. Print with [semihosting][semihosting], calls that QEMU answers with
`-semihosting` and a debugger answers on a board. Then the same program works in both places.

Nothing rests on this program, so its code has a file of its own. `Cli.lean` is trusted and needs an independent
reading, so it gets as few lines as possible.

The Rust verifier Kani makes a unit test from an input that breaks a proof, and calls it [concrete playback][kani].

[semihosting]: https://www.qemu.org/docs/master/about/emulation.html#semihosting
[kani]: https://github.com/model-checking/kani/blob/25d30eb6adb312993c567b3a037df0df17636658/docs/src/reference/experimental/concrete-playback.md
