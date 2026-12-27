# Roadmap

Each milestone ends with something a user can do that was not possible before. The work is cut into
small tasks in [`tasks/`](../tasks/README.md); `python3 tools/tasks.py list` shows them in order.

| Milestone | What a user can do at the end | State |
|---|---|---|
| [1. Foundation](#1-foundation) | Ask about short code that only calculates, and get an answer that anyone can recheck | done |
| [2. Settle arithmetic](#2-settle-arithmetic) | Rely on getting an answer for such code | done |
| [3. Whole functions](#3-whole-functions) | Ask about functions with branches, memory and loops | under way |
| [4. Arm Cortex-M](#4-arm-cortex-m) | Ask about firmware for Cortex-M0 and M0+ | can start beside 3 |
| [5. Everyday use](#5-everyday-use) | Point Matchmark at two builds of a program and have it watch every change | parts can start now |

## 1. Foundation

A question goes in as a [claim file](claim-file.md). The answer is `equivalent`, `different` or
`unknown`, and the first two come with a [certificate](certificate.md). The processor model covers
the arithmetic of RV32I, the smallest RISC-V instruction set. GitHub checks every change on Linux,
and once a week on macOS too.

## 2. Settle arithmetic

Two pieces of code that only calculate should get a verdict nearly always. A *SAT solver*, a program
that searches for a solution to a huge puzzle of true and false, is good at exactly these questions.
It also writes down why there is no solution, and Lean's kernel can
[go through these steps](how-it-works.md#proofs-from-a-sat-solver). So the solver does the hard work
and nobody has to believe it.

This works for sums, differences, shifts, comparisons, the bitwise instructions and `lui`. So all
[examples](../examples/README.md) that do the same on both sides and that the model covers are
`equivalent`, including claims that limit an input. Long code with different calculations can still take
the solver too much time.

[Compiler pairs](../benchmarks/arithmetic/results.md) show how far this goes: of 104 pairs without a
branch, 100 got a verdict within two minutes each on GitHub's machines. For the other four, the solver
found no answer in time:

- `div3__compare-vs-div3__multiply`
- `div3__compare-vs-div3__other_scale`
- `div3__multiply-vs-div3__other_scale`
- `rem3__compare-vs-rem3__multiply`

They divide by three with an estimate, and then correct it in different ways. These ways agree only for
small numbers, and what the estimate leaves over is always small, but the solver does not find that out.
[bounded-results](../tasks/bounded-results.md) is the task that would tell it.

**Done when**

- there are at least 100 pairs without a branch that a compiler made from small C functions, at two
  optimization levels or from two ways to write the function,
- 95 in a hundred of them get a verdict within two minutes each on GitHub's machines, and
- the other pairs are listed with their reasons.

## 3. Whole functions

Real functions decide, read and write memory, and repeat. [The
plan](design/beyond-straight-line.md) adds this in the following order:

1. branches and jumps that only go forward (done),
2. reading and writing memory that the claim names (claim files can name parts; search is not yet implemented),
3. loops with a known largest number of rounds (done, up to 4,096 steps),
4. loops without one.

`equivalent` keeps its meaning: both pieces of code end, and with the same results. A pair that uses
memory outside of what the claim names gets no verdict.

**Done when** these pairs get a verdict, each with a certificate:

- an absolute value with a branch and one without,
- the same C function with a stack frame, compiled at two optimization levels,
- a checksum (CRC-32) bit by bit and with a table,
- a copy loop byte by byte and word by word, for every length,
- 95 in a hundred of the [compiler pairs](../benchmarks/arithmetic/README.md) that have a branch
  (done: all 16).

## 4. Arm Cortex-M

A second processor model, for Armv6-M: the instruction set of the Cortex-M0 and M0+. [The
plan](design/cortex-m.md) starts with five arithmetic instructions and `bx lr`. Whatever milestones
2 and 3 build for RISC-V should then work here too, and what does not is moved to a common place.
The search can now settle claims about the modeled straight-line Arm code both ways, with a proof that both
sides do the same or that they differ. Covering more instructions remains open.

**Done when** the arithmetic examples exist for Armv6-M as well and get the same answers, and the
model has been compared with QEMU and objdump the way the RISC-V model was.

## 5. Everyday use

- Take a function straight out of a compiled program (an ELF file) by its name.
- Compare two builds of a whole program: which functions changed, and what is the answer for each?
- Cover what RISC-V firmware is really made of: the compressed and the multiply instructions.
- Do not ask the same question twice: keep proofs, but let the judge look at them each time.
- A ready-made GitHub check that other projects can add in a few lines.
- Releases that install with one command. The release workflow and the install script are there;
  the [first release](../tasks/first-release.md) is still to be made.

**Done when** another open-source firmware project uses it on its own changes.

## Later

More processors: Armv7-M, x86-64, PowerPC VLE, TriCore. Interrupts and devices. Suggestions for
claims by an AI, which a person then reviews. A second checker built on other foundations, such as
[Rattle's](research/rattle-and-antt.md).

## Risks

| What could go wrong | What we do about it |
|---|---|
| The processor model is wrong somewhere, and with it every verdict about that instruction | It is [compared](model-check.md) with objdump, QEMU and the official Sail model on 30,000 cases. Every week, [planted mistakes](model-check.md#planted-mistakes) show whether it would notice a wrong model |
| The question was wrong: the conditions do not hold where the code is really used | The answer and the certificate repeat every condition, and `matchmark show` says them in words |
| Proofs become too big or too slow | Every step has a time limit, and the answer is then `unknown`. The examples show at once what became slower |
| Somebody weakens a line that verdicts rest on, by accident or on purpose | These lines are few, an audit goes through them, somebody else has to [read](readings/README.md) every change, and the tests try to get wrong verdicts |
| A new Lean version changes the judge | The version is pinned. Version 4.38 [no longer brings](https://github.com/leanprover/lean-action) two of today's six checkers, so moving up is a task of its own |
| A processor manual may not be copied | The models are written by people and agents who read it. The repository holds no manuals |

## Open questions

- Are two programs that both run forever equivalent? For now `equivalent` says that both return.
- How should a call to a function be treated when that function is not part of the question?
- Is "the new code may do more than the old" worth an answer of its own?
- Which processor comes after Cortex-M?
