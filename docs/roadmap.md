# Roadmap

**The goal:** any function, of any program, for any processor. You point Matchmark at the old build and the new one.
For every function that changed it says `equivalent` with a proof, `different` with an input that shows it, or
`unknown` with the reason.

| Milestone | What a user can do at the end | State |
|---|---|---|
| [1. Foundation](#1-foundation) | Ask about short code that only calculates, and get an answer that anyone can recheck | done |
| [2. Settle arithmetic](#2-settle-arithmetic) | Rely on getting an answer for code that only calculates | done |
| [3. Whole functions](#3-whole-functions) | Ask about functions with branches, memory and loops | under way |
| [4. Arm Cortex-M](#4-arm-cortex-m) | Ask about firmware for Cortex-M0 and M0+ | under way |
| [5. Everyday use](#5-everyday-use) | Point Matchmark at two builds of a program and get an answer for every function that changed | under way |
| [6. A frame for every processor](#6-a-frame-for-every-processor) | Ask about firmware for Cortex-M3 and M4, and add a processor that is missing | under way |
| [7. The common processors](#7-the-common-processors) | Ask about programs for phones, PCs and servers | planned |
| [8. Interrupts and devices](#8-interrupts-and-devices) | Ask about drivers and interrupt handlers | planned |
| [9. More processors](#9-more-processors) | Ask about TriCore, PowerPC and other processors that sit inside of machines | planned |

Tasks are files in [`tasks/`](../tasks/README.md), and each open one has an issue under its [milestone on
GitHub](https://github.com/Runitupshawty/matchmark/milestones). A processor that somebody contributes can come at any
time, whatever its place in this list: [adding a processor](adding-a-processor.md) has the steps.

## 1. Foundation

A question goes in as a [claim file](claim-file.md). The answer is `equivalent`, `different` or `unknown`, and the
first two come with a [certificate](certificate.md).

- [x] A model of the arithmetic of RV32I, the smallest RISC-V instruction set, and of the instructions of RV32IM that
  multiply and divide
- [x] A judge that asks every proof checker that comes with Lean
- [x] Certificates that anyone can recheck
- [x] Checks on GitHub for every change on Linux, and once a week on macOS and Windows

## 2. Settle arithmetic

RISC-V code that only calculates, without multiplying or dividing, gets a verdict, `equivalent` or `different`, nearly
always. A *SAT solver*, a program that searches for a solution to a huge puzzle of true and false, answers the question.
It also writes down why there is no solution, and Lean's kernel [goes through these
steps](how-it-works.md#proofs-from-a-sat-solver), so nobody has to believe the solver.

This works for sums, differences, shifts, comparisons, the bitwise instructions and `lui`, also in claims that limit an
input. Long code with different calculations can take the solver too much time.

[Compiler pairs](../benchmarks/arithmetic/results.md) measure it. Of 104 pairs without a branch, 100 get a verdict within
two minutes each on GitHub's machines. For the other four the solver finds no answer in time:

- `div3__compare-vs-div3__multiply`
- `div3__compare-vs-div3__other_scale`
- `div3__multiply-vs-div3__other_scale`
- `rem3__compare-vs-rem3__multiply`

They divide by three with an estimate, and then correct it in different ways. These ways agree only for small numbers,
and what the estimate leaves over is always small, but the solver does not find that out. Telling the solver this is
[planned](../tasks/bounded-results.md).

**Done when**

- [x] there are at least 100 pairs without a branch that a compiler made from small C functions, at two optimization
  levels or from two ways to write the function,
- [x] 95 in a hundred of them get a verdict within two minutes each on GitHub's machines, and
- [x] the other pairs are listed with their reasons.

## 3. Whole functions

Functions decide, read and write memory, and repeat. [Branches, memory and loops](design/beyond-straight-line.md) has
the design. `equivalent` keeps its meaning: both pieces of code end, and with the same results. A pair that uses memory
outside of what the claim names gets no verdict.

- [x] Branches and jumps
- [x] Loops with a known largest number of rounds, up to 4,096 steps
- [x] Parts of memory in the model and in claim files
- [x] Proofs about loads and stores at a register's first value plus a constant
- [x] Stores to several buffers that the claim keeps apart
- [x] Proofs about addresses that depend on the input, as in a [table lookup](how-it-works.md#tables)
- [x] Loads and stores in the [search for differences](how-it-works.md#differences-in-memory)
- [x] Claims that give the [numbers in a part of memory](claim-file.md#given-numbers), such as a table
- [ ] Loops without a known limit

**Done when** these pairs get a verdict, each with a certificate:

- [x] an absolute value with a branch and one without,
- [x] the same C function [with a stack frame](../examples/c-without-optimization/README.md), compiled at two
  optimization levels,
- [ ] a checksum (CRC-32) bit by bit and with a table: [`unknown`](../examples/crc32-table/README.md) with a table of
  256 words, until [lookups in large tables are cheaper](../tasks/large-table-lookups.md),
- [ ] a copy loop byte by byte and word by word, for every length,
- [x] 95 in a hundred of the [compiler pairs](../benchmarks/arithmetic/README.md) that have a branch (all 16 do).

## 4. Arm Cortex-M

Firmware for the Cortex-M0 and M0+, whose instruction set is Armv6-M. [Armv6-M](design/cortex-m.md) has the design.

- [x] `equivalent` and `different`, with claim files and certificates, for straight-line code of covered instructions
  that ends with `bx lr`
- [x] [Examples](../examples/README.md) whose answers the solver Z3 confirms independently
- [x] `mov` and `add` with any register up to `lr`, and `nop`
- [ ] [Multiplication](../tasks/arm-multiply.md)
- [x] [Constants](../tasks/arm-load-constants.md) that stand behind the code
- [x] [Branches in the model](../tasks/arm-branches-in-the-model.md), and differences in code with branches and loops
- [ ] Branches, loops and memory, as on RISC-V ([design](design/cortex-m.md#branches-memory-and-the-stack)):
  [the image in RISC-V code](../tasks/arm-image.md),
  [proofs with branches](../tasks/arm-prove-branches.md),
  [loads and stores](../tasks/arm-memory-in-the-model.md),
  [memory in claims](../tasks/arm-memory-in-claims.md),
  [the stack](../tasks/arm-stack-in-the-model.md),
  [differences with memory](../tasks/arm-memory-differences.md),
  [proofs with memory](../tasks/arm-prove-memory.md),
  [whole compiled functions](../tasks/arm-whole-functions.md) and
  [addresses in the code](../tasks/arm-code-addresses.md)
- [ ] [Calls](../tasks/arm-calls.md), after [the one statement](../tasks/one-frame.md) for all processors
- [ ] A condition that says that an argument is a [small signed number](../tasks/arm-signed-arguments.md)

**Done when**

- [ ] the arithmetic examples exist for Armv6-M as well and get the same answers, and
- [ ] the model of all instructions of this milestone has been compared with QEMU and objdump the way the RISC-V model
  was.

## 5. Everyday use

At the end of this milestone, Matchmark takes two builds of a program and answers for every function that changed.

- [x] Take a function out of a compiled program (an ELF file) by its name
- [x] Keep proofs, so that the same question is not searched for twice. The judge looks at a kept proof each time
- [x] Cover the 16-bit instructions of RISC-V in claims and in compiled files
- [ ] Take [Armv6-M functions](../tasks/arm-functions-from-elf.md) out of compiled programs
- [x] Find differences in code that multiplies or divides
- [ ] Prove that such code [does the same](../tasks/prove-products.md)
- [ ] Functions that call others. [A call is an event](design/calls.md): in
  [claim files](../tasks/calls-in-claim-files.md), with [differences](../tasks/find-call-differences.md),
  [proofs](../tasks/prove-calls.md), [claims from compiled programs](../tasks/calls-from-elf.md), with
  [functions that never return](../tasks/calls-that-never-return.md) and
  [parts that compilers split off](../tasks/cold-parts-in-builds.md)
- [ ] Code whose global variables moved to other addresses. [What the answers mean](design/moved-variables.md): in
  [claim files](../tasks/variables-in-claim-files.md), for [the judge](../tasks/judge-moved-variables.md), with
  [differences](../tasks/run-moved-variables.md), [proofs](../tasks/prove-moved-variables.md),
  [`auipc`](../tasks/auipc-addresses.md), [addresses in parts of memory](../tasks/addresses-in-parts.md),
  [claims from compiled programs](../tasks/variables-from-elf.md) and in
  [`matchmark builds`](../tasks/builds-moved-variables.md)
- [x] List [which functions differ](../tasks/compare-builds.md) between two builds of a program
- [x] [Answer for each of them](../tasks/builds-claims.md)
- [x] [Set the rules for all their claims in one file](../tasks/builds-rules.md)
- [x] [Name the stack frame](../tasks/claims-stack-frame.md) in claims from compiled files
- [x] [Name more memory in the rules](../tasks/rules-keep-the-frame.md) and keep the stack frame
- [ ] [Given numbers in the rules](../tasks/rules-refuse-holds.md) reach the claim or are refused
- [ ] Answers that say more: [what no trial run reached](../tasks/say-what-was-not-tried.md),
  [a test program](../tasks/replay-a-difference.md) that shows a difference on a board, and
  [a condition](../tasks/suggest-a-condition.md) under which two versions agree
- [ ] A [GitHub check](../tasks/github-check.md) that other projects add in a few lines
- [x] [Releases](https://github.com/Runitupshawty/matchmark/releases) that install with one command

**Done when** another open-source firmware project uses it on its own changes.

## 6. A frame for every processor

The milestone adds a *frame*, which is one place for what processors have in common. A new processor then brings only
what is different about it: its registers and flags, how the bits of an instruction are read, what one instruction does,
how a function gets its arguments and returns, and which results are compared. Armv7-M, the instruction set of the
Cortex-M3 and M4, is the first processor to be built on it.

[A guide](adding-a-processor.md) leads through the steps, and an AI agent can do most of the work. The milestone also
brings a command that says what is missing for a processor, and answers that name the model and say how it was checked,
or `not reviewed` if nobody but its author has read it.

- [x] For a compiled file of a processor that is not covered, say which processor it is
- [x] A guide for adding a processor
- [ ] One statement for all processors
- [ ] Armv7-M
- [ ] Comparisons with [a real board](../tasks/compare-with-a-board.md) and with [Ghidra's descriptions of
  processors](../tasks/draft-from-sleigh.md)
- [ ] [Proofs](../tasks/prove-against-sail.md) that the RISC-V model does the same as the official one
- [ ] [A page](../tasks/coverage-page.md) that shows for every processor what is covered and how it was checked

**Done when**

- [ ] RISC-V and Armv6-M go through the frame, and every example and benchmark has the answer that it had before,
- [ ] the instructions without floating point that GCC uses for a Cortex-M3 are covered, and the model has been
  compared with QEMU and objdump as the other two were,
- [ ] an agent or a person who had never worked on Matchmark has added a small processor with nothing but the guide, and
- [ ] the page about what is covered also shows where help is needed.

## 7. The common processors

64-bit RISC-V, 64-bit Arm, x86-64, and 32-bit Arm as in older phones and in many boards that run Linux. A function that
is only complete when the program is loaded, such as one that calls a shared library, is compared by its calls.
[Events](design/README.md#events) says how.

**Done when**, for each of the four,

- [ ] the instructions that compilers use for the [C functions of the benchmark](../benchmarks/arithmetic/README.md) are
  covered,
- [ ] the model agrees with an emulator, and with a formal model by others where there is one, and
- [ ] 95 in a hundred of the benchmark's pairs get a verdict within two minutes each.

## 8. Interrupts and devices

At the end of this milestone, Matchmark compares drivers. Two drivers do the same if they do the same reads and writes
of the device, in the same order, whatever the device answers. What is known about a device, for example that a bit goes
to one after a while, stands in the claim as a condition. An interrupt can come between any two instructions and change
memory that the code is using, so a claim says which memory that is. [Events](design/README.md#events) has the exact
meaning, also for devices that write to memory by themselves (DMA).

**Done when**

- [ ] a driver for a serial port from an open-source project, compiled in two ways, is `equivalent`,
- [ ] the same driver with two writes in the wrong order is `different`, and
- [ ] a pair that only differs if an interrupt comes at a bad moment never gets `equivalent` when the claim says that
  interrupts can come.

## 9. More processors

TriCore and PowerPC with its short instructions (VLE), which many controllers in cars use. Then PowerPC without VLE, MIPS,
AVR, Xtensa, RH850 and V850, SuperH, the newer Cortex-M such as the M23 and M33, and Cortex-R, as somebody contributes
them.

A model for PowerPC VLE needs a real board to compare with: QEMU 11.2.0 [reads every PowerPC instruction as 32
bits](https://github.com/qemu/qemu/blob/v11.2.0/target/ppc/translate.c#L5061), and VLE has 16-bit ones.

**Done when**

- [ ] TriCore and PowerPC VLE meet the same three conditions as the [common processors](#7-the-common-processors), and
- [ ] somebody has added a processor that is not on this page.

## Outside the milestones

Floating-point and vector instructions. Code with one of them gets `unknown`, and the reason names the instruction.
