---
title: Compare a model with a real chip
milestone: 6
order: 40
status: open
needs:
size: medium
touches: tools, docs/model-check.md, Tests
check: tools/check.sh
---

## Goal

The processor models are compared with QEMU and other programs. A real chip is a better judge, and for some
processors there will be nothing else. Make the recorded runs for Armv6-M work on a board, so that anybody who
has one can repeat them with one command.

## Done when

- A small program runs the cases of `Tests/data/arm-execute.txt` on the chip and sends the results through the
  serial port. A script on the computer compares them with the record, and writes down the board, the chip, the
  date, the number of cases and every difference.
- The same program works in QEMU's `microbit` machine through its serial port, without the shortcut that the
  recording uses there (semihosting). So it can be tested without a board.
- [How the model is checked](../docs/model-check.md) says how to run it, and which boards it was run on by whom.
  If nobody has run it on a board yet, it says that.

## Notes

`tools/arm_model_check.py` makes the program for today's record. The first BBC micro:bit has a Cortex-M0. If you
have another board with a Cortex-M0 or M0+, take that one. Keep apart what is the same for every board and what
is not, because RISC-V boards come next.

People find this task through [issue 74](https://github.com/Runitupshawty/matchmark/issues/74). Write `Closes #74`
in the pull request.
