---
title: Find differences in code with branches
milestone: 3
order: 40
status: done
needs: branches-in-the-model
size: medium
touches: Matchmark/Prove/Different.lean, Matchmark/Prove/Input.lean, Matchmark/Cli.lean, Tests/Different.lean, Tests/Cli.lean, examples
check: tools/check.sh
---

## Goal

The search for an input that shows a difference goes through the instructions one after the other. Make
it follow branches and jumps, with a limit on the number of steps, so that `different` works for code
with branches and loops.

## Done when

- Two versions of a function with a branch, one with `blt` where the other has `ble`, get `different`
  with a certificate. This is a new example.
- So do two loops that differ only in the last round.
- Code that never returns for some input does not stop the search, and never gets a verdict because of
  that input.
- The search tries about as many inputs per second as before for code without branches. The pull request
  has the numbers.

## Notes

`Question.sources` lists the registers that can matter, found by going back through the code once. With
branches take every register read by a reachable instruction, every compared register written by one,
and `ra` if written. A branch can leave a written register unchanged on another path.

A proof of `different` computes `runFor` for one input. The number of steps is known from the search.
