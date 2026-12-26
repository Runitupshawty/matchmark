# 5. One language, and no dependencies

*Decided on 25 December 2026.*

The whole program is written in Lean: the processor models, the statements, the proof search, the
judge and the command line. Python is used only for work on the repository itself (`tools/`), with
nothing but its standard library. The project depends on nothing but Lean, not even on Mathlib, its
big library of mathematics.

## Why

- The claim that gets proved and the claim that the user wrote are the same Lean value. With a
  command line in another language, code that translates between the two would need to be trusted.
- One toolchain, pinned to one version, builds everything. A newcomer installs one program.
- Every dependency can break the build when it changes, and what is in the statement or the judge
  would also have to be trusted.

## What it costs

- Lean has fewer ready-made libraries, for example for reading ELF files or drawing graphs.
- The program needs Lean installed to run, not only to build, because it asks Lean's checkers.

## What would change the decision

A part that is not needed for a verdict and that a mature library in another language does much
better, such as a graphical interface. It would then call the `matchmark` command from outside.
