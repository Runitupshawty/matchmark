---
title: Run the recorded Armv6-M cases on a real chip
milestone: 6
order: 40
status: open
needs:
size: medium
touches: docs/model-check.md, tools, Tests
check: tools/check.sh
---

## Goal

Anybody who has a board with a Cortex-M0 or M0+ should be able to repeat the recorded runs for Armv6-M on its
chip with one command. The processor models are compared with QEMU and other programs. A real chip is a better
reference than a program, and for some processors there is no other.

## Done when

- A small program runs the cases of `Tests/data/arm-execute.txt` on the chip and sends the results through the
  serial port. A script on the computer compares them with the record, and writes down the board, the chip, the
  date, the number of cases and every difference.
- A fault, a missing line and a line that is cut off count as differences. A test puts in a wrong expected value,
  and the script reports it.
- The same program works in QEMU's `microbit` machine through its serial port, without the shortcut that the
  recording uses there (semihosting). So it can be tested without a board.
- [How the model is checked](../docs/model-check.md) says how to run it, and which boards it was run on by whom.
  If nobody has run it on a board, it says that.

## Notes

`tools/arm_model_check.py` makes the program for the QEMU record. The first BBC micro:bit has a Cortex-M0. A
different board with a Cortex-M0 or M0+ works as well. Keep what is the same for every board apart from what is
not, so that boards for RISC-V can use the common part.

[s2n-bignum](https://github.com/awslabs/s2n-bignum) compares its models with real processors in the same way. An
[audit](https://github.com/awslabs/s2n-bignum/pull/484) found what such a comparison can miss: flags that are never
set at the start, and a program counter that is not compared.
