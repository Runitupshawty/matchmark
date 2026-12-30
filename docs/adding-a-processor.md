# Adding a processor

These nine steps add a processor that is missing. Each step is one or a few pull requests, and each of those
fits into one sitting. Each step is of use without the ones after it, so a contribution can stop after any of
them.

If an AI agent does the work, this is all you have to tell it:

> Read AGENTS.md and docs/adding-a-processor.md, find out how far *your processor* is, and do the next step.

Matchmark covers two processors: RISC-V with 32 bits, and Armv6-M, the instruction set of the Cortex-M0 and
M0+. The table links the pull requests that did the steps for Armv6-M, as samples.

A new processor has files of its own, next to those for Armv6-M. [Milestone
6](roadmap.md#6-a-frame-for-every-processor) gives everything that processors have in common one place, with one
statement that takes the processor model as its parameter ([planned](../tasks/one-frame.md)).

## The steps

| Step | What there is at the end | Sample | Second reading |
|---|---|---|---|
| [1. Survey](#1-survey) | A page that says what there is to build on | | |
| [2. Plan](#2-plan) | A design, and a task for each step that follows | [the design for Armv6-M](design/cortex-m.md) | |
| [3. Decode](#3-decode) | The model knows what the bits of the first instructions mean | [#21][21] | yes |
| [4. Run](#4-run) | The model says what these instructions do, and when a function returns | [#32][32] | yes |
| [5. Compare](#5-compare) | Another program agrees with the model on many recorded runs | [#39][39] | |
| [6. Claim](#6-claim) | A definition of what the answers mean for this processor, and a judge that checks proofs of it | [#40][40] | yes |
| [7. Claim file](#7-claim-file) | `matchmark show` prints your code, and certificates can be checked again | [#46][46] | yes |
| [8. Search](#8-search) | `matchmark compare` answers `different`, and then also `equivalent` | [#56][56], [#66][66] | |
| [9. Examples](#9-examples) | Pairs of code with a known answer, which are checked with every change | [`examples/`](../examples/README.md) | |

[21]: https://github.com/Runitupshawty/matchmark/pull/21
[32]: https://github.com/Runitupshawty/matchmark/pull/32
[39]: https://github.com/Runitupshawty/matchmark/pull/39
[40]: https://github.com/Runitupshawty/matchmark/pull/40
[46]: https://github.com/Runitupshawty/matchmark/pull/46
[56]: https://github.com/Runitupshawty/matchmark/pull/56
[66]: https://github.com/Runitupshawty/matchmark/pull/66

*Second reading* means that the step changes files that verdicts rest on. Somebody who did not write the change
[reads it](../AGENTS.md#reading-trusted-code) before it is merged.

## Before you start

- **See how far it is.** `python3 tools/tasks.py list` shows the queue, [`research/`](research/README.md) the
  surveys and [`design/`](design) the designs. If your processor has tasks there, take the next one.
- **Tell others.** If there is no task for it, open a draft pull request called "Survey of" and the name of the
  processor. That shows that somebody is at it.
- **Start with ten instructions**, not with all of them. Take them through every step, and add more when the first
  answers are there: [these steps](../Matchmark/.agents/skills/add-instructions-to-a-model/SKILL.md) are for
  that.
- [CONTRIBUTING.md](../CONTRIBUTING.md#from-a-fork) says how to work from a fork, and
  [AGENTS.md](../AGENTS.md) has the rules and the commands.

## 1. Survey

One page in [`docs/research/`](research/README.md). You do not need to know Lean for it.
[How to survey a processor](research/survey-a-processor.md) has the questions. The page ends with about ten
instructions to start with, and with the programs or boards to compare them with.

## 2. Plan

One page in [`docs/design/`](design), with the same parts as [the one for Armv6-M](design/cortex-m.md):

- the first instructions as a table of their bits, what they do and which flags they set,
- the state: registers, flags, and whatever else an instruction can read or change,
- how a function returns, and which registers have to be what they were,
- the traps,
- a small claim file, with the name of the processor. Take the name of the instruction set and its version, such as
  `armv6-m`, not that of a chip,
- what the model is compared with.

[What the common parts expect](#what-the-common-parts-expect) belongs to this step too. If your processor does
not fit there, the plan says what has to change first.

The same pull request adds a file to [`tasks/`](../tasks/README.md) for each step that follows. Take the milestone that
names the processor on the [roadmap](roadmap.md), or 9 if none does.

## 3. Decode

A new file in `Matchmark/Trusted/` with the instructions as a type and a function `decode` from bits to
instructions. A person or an AI agent writes the model from the processor's manual. No program translates it
from another project's description. Anything that you do not cover gives `none`, and so does every encoding
that the manual leaves open. A script gives all encodings of the first instructions, their neighbours and
random numbers to a disassembler and writes the answers down in `Tests/data/`. A test compares them with
`decode`.

## 4. Run

In the same file: the state, `step`, which carries out one instruction, and `Returns`, which says when a run ends and
with what. A proof that a run cannot end in two ways (`Returns.unique`) belongs to it. If the processor would
stop with a fault, `step` gives `none`, and there will be no verdict about such a run.

## 5. Compare

Run each instruction in an emulator or on a board, with corner cases and random numbers, and write the results down
in `Tests/data/`. A test compares them with `step`, and [how the model is checked](model-check.md) says how to
repeat it. A formal model by others, Ghidra's descriptions (SLEIGH) and a disassembler are further things to
compare with. If they disagree, the manual decides. The design for Armv6-M asks for at least 200 runs of each
instruction. Two emulators that share their code count as one.

Without an emulator or a board, this step and the ones after it cannot be done: a verdict must not rest on a
model that nobody could check.

## 6. Claim

A file next to the model says what a claim is and what `Equivalent` and `Different` mean, as
[`ArmClaim.lean`](../Matchmark/Trusted/ArmClaim.lean) does. [`Challenge.lean`](../Matchmark/Trusted/Challenge.lean)
writes a claim as a Lean statement, and [`Project.lean`](../Matchmark/Trusted/Project.lean) puts the new files into the
folder in which proofs are checked. [What you have to trust](trusted-base.md) lists every such file.

Tests give the judge proofs of the wrong thing, and it has to refuse them.
[Planted mistakes](model-check.md#planted-mistakes) show whether the tests would notice a wrong line.

## 7. Claim file

[`ClaimFile.lean`](../Matchmark/Trusted/ClaimFile.lean) learns the new name after `"processor"`, the names of the
registers and the size of an instruction, [`Show.lean`](../Matchmark/Show.lean) how to print them, and
[claim files](claim-file.md) describes both. From here on `matchmark compare` takes such a claim, and says
`unknown`.

## 8. Search

Nothing here can make a verdict wrong, because the judge looks at every proof.

First `different`: run both sides with many inputs until their results differ, and let Lean run that input again.
The [part that tries inputs](../Matchmark/Prove/Search.lean) is the same for all processors.
[`ArmRun.lean`](../Matchmark/Prove/ArmRun.lean) and [`ArmDifferent.lean`](../Matchmark/Prove/ArmDifferent.lean)
hold what is not.

Then `equivalent`: write each instruction as a list of calculations for which there are
[conditions for the SAT solver](how-it-works.md#proofs-from-a-sat-solver), and prove that the list does the
same as `step`. [`Sat/Arm.lean`](../Matchmark/Prove/Sat/Arm.lean) has this for Armv6-M. Then turn whole code into
RISC-V code that does the same, as [`ArmImage.lean`](../Matchmark/Prove/ArmImage.lean) does, and the search for RISC-V
follows its branches and loops.

## 9. Examples

At least eight small pairs of code in [`examples/`](../examples/README.md), half of them `different`. Another tool, not
Matchmark, says what the right answer is for each.

## What the common parts expect

Read this list before step 3.

- **Numbers of 32 bits.** The search calculates with 32 registers of 32 bits, of which the first is always zero.
  For Armv6-M, `r0` to `lr` and the four flags take 19 of the others, and the rest hold numbers on the way. More
  registers or 64 bits need a change to the search first, in a task of its own.
- **Branches and loops.** Proofs follow them in RISC-V code, as [Branches, memory and
  loops](design/beyond-straight-line.md) says, and so in every code that is turned into RISC-V code.
- **Sizes of instructions.** [A place in the code](design/README.md#places-in-the-code) is a count of
  instructions, whatever their size. RISC-V code mixes instructions of 16 and of 32 bits. The Arm model has
  16-bit instructions only.
- **Memory.** Only the RISC-V model has memory, where the lowest byte of a number comes first.
- **A return through a register**, as with `ret` on RISC-V and `bx` on Arm. Not covered for any processor:
  a return instruction that takes its address from the stack, a return that reads registers back from memory
  (TriCore), and a call that gives the registers new numbers (Xtensa).
- **One instruction after the other.** Untested: an instruction that is carried out after a jump (a *delay
  slot*), and one that is carried out only under a condition. `step` can describe both.
- **Claim files by hand.** `matchmark claim` takes functions out of RISC-V files only. Reading the files of
  another processor is a task of its own.

## Use before the second reading

`matchmark` can use your processor as soon as you have built it from your branch, without the second reading. An answer
does not say whether somebody else has read the model, so say that yourself when you show one to somebody. A
`not reviewed` note in answers and certificates is [planned](../tasks/one-frame.md).

## When a processor is complete

A processor is complete when it meets the three conditions of the
[common processors](roadmap.md#7-the-common-processors): the instructions that compilers use for the benchmark
are covered, the model agrees with an emulator, and with a formal model by others where there is one, and 95 in
a hundred of the benchmark's pairs get a verdict within two minutes each. The [README](../README.md) says what
works and what does not.

If you are stuck, or if this page is wrong or leaves something out, [open an
issue](https://github.com/Runitupshawty/matchmark/issues/new/choose).
