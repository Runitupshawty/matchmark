# Roadmap

**Where this is going:** any function, of any program, for any processor. You point Matchmark at the old
build and the new one. For every function that changed it says `equivalent` with a proof, `different` with
an input that shows it, or `unknown` with the reason.

Each milestone ends with something a user can do that was not possible before. "Done" means that it works
today. Everything else is a plan, and [the examples](../examples/README.md) show what works of it so far.

The work is cut into small tasks in [`tasks/`](../tasks/README.md); `python3 tools/tasks.py list` shows them
in order. Milestones 3, 4 and 5 go on side by side. The later ones have a few tasks that somebody can do now,
most of them without knowing Lean: finding out what there is to build on, or trying something out.

| Milestone | What a user can do at the end | State |
|---|---|---|
| [1. Foundation](#1-foundation) | Ask about short code that only calculates, and get an answer that anyone can recheck | done |
| [2. Settle arithmetic](#2-settle-arithmetic) | Rely on getting an answer for such code | done |
| [3. Whole functions](#3-whole-functions) | Ask about functions with branches, memory and loops | under way |
| [4. Arm Cortex-M](#4-arm-cortex-m) | Ask about firmware for Cortex-M0 and M0+ | under way |
| [5. Everyday use](#5-everyday-use) | Point Matchmark at two builds of a program and have it watch every change | under way |
| [6. A frame for every processor](#6-a-frame-for-every-processor) | Ask about firmware for Cortex-M3 and M4, and add a processor that is missing | planned |
| [7. The common processors](#7-the-common-processors) | Ask about programs for phones, PCs and servers | planned |
| [8. Interrupts and devices](#8-interrupts-and-devices) | Ask about drivers and interrupt handlers | planned |
| [9. More processors](#9-more-processors) | Ask about TriCore, PowerPC and other processors that sit inside of machines | planned |

[Decision 7](decisions/0007-order-of-processors.md) says why the processors come in this order. A processor
that somebody brings along does not have to wait for its turn: [adding a processor](adding-a-processor.md) has
the steps.

## 1. Foundation

A question goes in as a [claim file](claim-file.md). The answer is `equivalent`, `different` or
`unknown`, and the first two come with a [certificate](certificate.md). The processor model covers
the arithmetic of RV32I, the smallest RISC-V instruction set, and the instructions of RV32IM that multiply
and divide. GitHub checks every change on Linux, and once a week on macOS and Windows too.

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
2. reading and writing memory that the claim names (claim files can name parts; the searches do not follow
   loads and stores yet),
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
plan](design/cortex-m.md) covers arithmetic instructions and `bx lr`. Whatever milestones
2 and 3 build for RISC-V should then work here too, and what does not is moved to a common place.
The search can now settle claims about the modeled straight-line Arm code both ways, with a proof that both
sides do the same or that they differ. The Arm examples have independent Z3 evidence and match today's
answers. Covering more instructions remains open.

**Done when** the arithmetic examples exist for Armv6-M as well and get the same answers, and the
model has been compared with QEMU and objdump the way the RISC-V model was.

## 5. Everyday use

- Take a function straight out of a compiled program (an ELF file) by its name.
- Compare two builds of a whole program: which functions changed, and what is the answer for each?
- Cover what RISC-V firmware is really made of: the compressed and the multiply instructions.
  The 16-bit forms of all covered instructions work in claims, and taking them from
  [compiled files](../tasks/elf-compressed.md) comes next. The model has the multiply and divide
  instructions, and Matchmark finds differences in code with them. Proofs that such code does the same
  are [still to come](../tasks/prove-products.md).
- Functions that call others. Nearly every function of a real program does, and today each of them is
  `unknown`. [This task](../tasks/meaning-of-calls.md) decides what a claim can say about a call.
- Do not ask the same question twice: keep proofs, but let the judge look at them each time.
- A ready-made GitHub check that other projects can add in a few lines.
- Releases that install with one command. The release workflow and the install script are there;
  the [first release](../tasks/first-release.md) is still to be made.

**Done when** another open-source firmware project uses it on its own changes.

## 6. A frame for every processor

RISC-V and Armv6-M each have a model, a statement and a part of the search of their own, and a good deal of
that is there twice. A third copy would be one too many. So what every processor has in common gets one place,
and a new processor only brings what is different about it: its registers and flags, what the bits of an
instruction mean, what one instruction does, and how a function gets its arguments and returns.

Armv7-M, the instruction set of the Cortex-M3 and M4, is the first one to be built this way.

The other half of the milestone is for everybody whose processor is missing. Matchmark says so when it gets
a file for one. [A guide](adding-a-processor.md) leads through the steps, one command says what is still missing,
and an AI agent can do most of the work. The answer then names the model and says how it was checked. Whoever
only needs it on their own computer does not have to wait until somebody else has read it, but the answer has
to say that too. So far only the guide is there, and its steps get shorter with the frame.

**Builds on** milestone 4, which shows what two processors have in common.

**Done when**

- RISC-V and Armv6-M go through the frame, and every example and benchmark has the answer that it had before,
- the instructions without floating point that GCC uses for a Cortex-M3 are covered, and the model has been
  compared with QEMU and objdump as the other two were,
- an agent or a person who had never worked on Matchmark has added a small processor with nothing but the
  guide, and
- a page shows for every processor what is covered, how it was checked and where help is needed.

**Not decided yet**

- Is there one statement for all processors, or one for each? [So far](design/cortex-m.md#a-statement-of-its-own)
  each has its own, because that is easier to read.
- How much of a model can a program write? Ghidra describes [many
  processors](https://github.com/NationalSecurityAgency/ghidra/tree/master/Ghidra/Processors) in a language
  called SLEIGH. A [comparison with real processors](https://www.usenix.org/conference/usenixsecurity26/presentation/chesser)
  found 125 mistakes in such descriptions. So they could give a first draft, which is then checked like any
  other model.

**To start with:** [say which processor a file is for](../tasks/name-the-processor.md),
[survey Armv7-M](../tasks/survey-armv7-m.md), [try out a draft from
SLEIGH](../tasks/draft-from-sleigh.md), [run the comparison on a real board](../tasks/compare-with-a-board.md),
[the page about what is covered](../tasks/coverage-page.md).

## 7. The common processors

Most programs run on one of these, so they come next: 64-bit RISC-V, 64-bit Arm, x86-64, and 32-bit Arm as in
older phones and in many boards that run Linux. They are bigger than what is there so far, but there is more
to compare with, too: emulators, and for Arm and RISC-V also formal models by others.

**Builds on** milestone 6, and for whole programs on calls and ELF files from milestone 5.

**Done when**, for each of the four,

- the instructions that compilers use for the [C functions of our benchmark](../benchmarks/arithmetic/README.md)
  are covered,
- the model agrees with an emulator, and with a formal model by others where there is one, and
- 95 in a hundred of the benchmark's pairs get a verdict within two minutes each.

**Not decided yet**

- When do floating point and vector instructions come? The first models leave them out.
- How is a function treated that is only complete when the program is loaded, such as one that calls a
  shared library?

**To start with:** a survey of [64-bit RISC-V](../tasks/survey-rv64.md), of
[64-bit Arm](../tasks/survey-aarch64.md) or of [x86-64](../tasks/survey-x86-64.md).

## 8. Interrupts and devices

A register of a device looks like memory but is something else. Reading it twice can give two different
numbers, and each write does something in the world outside. So two drivers do the same if they do the same
reads and writes, in the same order, whatever the device answers. What somebody knows about a device, for
example that a bit goes to one after a while, stands in the claim as a condition.

An interrupt can come between any two instructions and change memory that the code is just using. So two pieces
of code that do the same without interrupts may differ with them.

**Builds on** memory in proofs, from milestone 3. The processor does not matter much, so this can go on beside
milestone 7.

**Done when**

- a driver for a serial port from an open-source project, compiled in two ways, is `equivalent`,
- the same driver with two writes in the wrong order is `different`, and
- a pair that only differs if an interrupt comes at a bad moment never gets `equivalent` when the claim says
  that interrupts can come.

**Not decided yet**

- How does a claim say which memory an interrupt handler may change, and when?
- May the new code leave out a read that has no effect, or do two writes at once?
- What about devices that write to memory by themselves (DMA)? Timing stays out of it.

**To start with:** [write down what the answers mean for code that talks to
devices](../tasks/meaning-of-devices.md).

## 9. More processors

First TriCore and PowerPC with its short instructions (VLE), which many controllers in cars use. Then the
others, as somebody needs them: PowerPC without VLE, MIPS, AVR, Xtensa, RH850 and V850, SuperH, the newer
Cortex-M such as the M23 and M33, and Cortex-R.

They come late because they are harder to check, not because they matter less. For PowerPC VLE, for example,
there is no QEMU to compare with: version 11.2.0 [reads every PowerPC instruction as 32
bits](https://github.com/qemu/qemu/blob/v11.2.0/target/ppc/translate.c#L5061), and VLE has 16-bit ones. The
tools of milestone 6 that run a comparison on a real board are for this.

**Builds on** milestone 6.

**Done when** TriCore and PowerPC VLE meet the same three conditions as the [common
processors](#7-the-common-processors), and somebody has added a processor that nobody here had planned.

**To start with:** a survey of [TriCore](../tasks/survey-tricore.md) or of
[PowerPC VLE](../tasks/survey-powerpc-vle.md).

## Later

Suggestions for claims by an AI, which a person then reviews. A second checker built on other foundations,
such as [Rattle's](research/rattle-and-antt.md).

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
- How should a call to a function be treated when that function is not part of the question? [A
  task](../tasks/meaning-of-calls.md) is to answer that.
- Is "the new code may do more than the old" worth an answer of its own?

Milestones 6 to 8 have open questions of their own.
