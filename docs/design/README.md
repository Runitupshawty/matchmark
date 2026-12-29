# Design

What Matchmark's answers mean, what they rest on and how its parts fit together. Four pages have the details of
one part each: [branches, memory and loops](beyond-straight-line.md), [calls](calls.md),
[moved variables](moved-variables.md) and [Armv6-M](cortex-m.md).

## Answers

There are three answers. Each has one strict meaning, and there are no grades such as "probably".

| Answer | What is proved |
|---|---|
| `equivalent` | At least one input meets the conditions of the claim. For every input that does, both sides return, to the same address and with the same values in everything that is compared |
| `different` | For one input that meets the conditions, both sides return, and their results differ. The answer shows this input |
| `unknown` | Neither of the two. The answer gives the reason |

- **Code that does not end** for some input never gets `equivalent`, because `equivalent` says that both sides
  return.
- **New code that is meant to do something else** for some inputs, such as in a corner case that was repaired, is
  compared for the others: a condition of the claim leaves those inputs out.
- **Everything else is `unknown`:** a timeout, a crash, an instruction that the model does not cover, a solver that
  only says "yes".

## Proofs

Statements and proofs are written in [Lean 4](https://lean-lang.org/). The search proposes a proof and the judge
decides. The judge writes the statement from the claim, compares it with the statement that the proof is about,
allows no axioms but Lean's three standard ones (`propext`, `Quot.sound` and `Classical.choice`), and gives the
proof to every proof checker that comes with the pinned version of Lean. If one of them refuses it, the answer is
`unknown`.

With Lean 4.37.1 these are six checkers: [Lean's own kernel](https://github.com/leanprover/lean4) in two modes,
[nanoda](https://github.com/ammkrn/nanoda_lib), [lean4lean](https://github.com/digama0/lean4lean),
[con-leche](https://github.com/leanprover/con-leche) and [con-ron](https://github.com/leanprover/con-ron). For
con-leche there is a public proof, itself checked by Lean, that it never accepts a proof of a falsehood. con-ron
carries that proof over to a version in another programming language.

The search may use anything: test runs, a *SAT solver* (a program that searches for a solution to a huge puzzle of
true and false), an AI. What it finds is a hint.

- An input that a solver finds is run in the processor model, and that run is what gets proved.
- When a solver finds that there is no such input, Lean's kernel goes through
  [the steps that it wrote down](../how-it-works.md#proofs-from-a-sat-solver).
- A proof that rests on compiled code gets no verdict. Lean's `bv_decide` makes such proofs: they need an axiom that
  says that the compiled program is right, and one mistake in the compiler could then prove anything.

## Certificates

A [certificate](../certificate.md) is a folder with the claim, the verdict and the finished proof in Lean's
[export format](https://github.com/leanprover/lean4export). It holds data and no source code, because building a
Lean file can run any program on the computer that builds it. `matchmark recheck` writes the statement again from the
claim and has the proof judged. Nothing from the folder is ever built or run.

- A certificate is checked with the versions of Matchmark and Lean that made it. The processor model is part of the
  statement, and Lean's library is part of the proof.
- A proof takes about 8 to 9 megabytes for `different` and 23 megabytes or more for `equivalent`, because it contains
  everything from Lean's library that it uses.

## Language and dependencies

The whole program is written in Lean: the processor models, the statements, the proof search, the judge and the
command line. The claim that gets proved and the claim that the user wrote are the same Lean value, so no translation
between two languages has to be trusted.

Matchmark depends on nothing but Lean, not even on Mathlib, its big library of mathematics. It needs Lean to run and
not only to build, because it asks Lean's checkers.

The Python tools for the repository, in [`tools/`](../../tools), use nothing but Python's standard library.

## Processors

A processor model says what the bits of an instruction mean, what one instruction does and when a function returns.
[`RV32.lean`](../../Matchmark/Trusted/RV32.lean) is the model for RV32I with the M and C extensions, and
[`Armv6M.lean`](../../Matchmark/Trusted/Armv6M.lean) the one for Armv6-M.

- **Models are written from the processor's manual**, by a person or an AI agent, and
  [compared with other tools](../model-check.md): a disassembler, an emulator and, where there is one, a formal model
  by others. No program translates a model from another project's description. Comparisons with
  [Ghidra's descriptions of processors](../../tasks/draft-from-sleigh.md) and with
  [a real board](../../tasks/compare-with-a-board.md) are part of milestone 6.
- **Each processor has its own statement** of what the answers mean, in the same form:
  [`Claim.lean`](../../Matchmark/Trusted/Claim.lean) and [`ArmClaim.lean`](../../Matchmark/Trusted/ArmClaim.lean).
- **Floating-point and vector instructions** are outside of the models. Code with one of them gets `unknown`, and the
  reason names the instruction.

[Milestone 6](../roadmap.md#6-a-frame-for-every-processor) puts what processors have in common in one place:

- One statement for all processors takes the model as its parameter. A processor brings its registers and flags, how the
  bits of an instruction are read, what one instruction does, how a function gets its arguments and returns, and
  which results are compared.
- A model that nobody else has read can be used by whoever wrote it. The answer and the certificate name the model and
  say `not reviewed`.

The [roadmap](../roadmap.md) has the order of the processors. A processor that somebody contributes can come at any
time: [adding a processor](../adding-a-processor.md) has the steps.

## Events

Calls, devices and interrupts are not covered. Milestones [5](../roadmap.md#5-everyday-use) and
[8](../roadmap.md#8-interrupts-and-devices) add them, with one meaning for all three.

An *event* is a call to a function that the claim names, or a read or write of memory that the claim marks as
`shared`. Both sides have to produce the same events in the same order, whatever comes back from each of them, and end
with the same results.

- **Calls.** If the code of the called function is part of the claim, the run goes through it. If the claim only names
  the function, the call is an event: the same function, with the same arguments and the same memory. After it both
  sides go on with the same unknown values in what the function returns and in the memory that it may change. Each side
  has a stack of its own, so the claim names the parts of its stack that a caller gives away: arguments on the stack,
  and the bytes behind the address of a local variable. If the code gives away an address in the stack without them,
  the answer is not `equivalent`. Functions are matched by their names and not by their addresses. The answer lists for each
  function that is only named what it takes for granted, such as that the function returns and keeps the registers
  that the calling convention protects. A call into a shared library is such a call. [Calls](calls.md) has the exact
  definitions and examples.
- **Devices.** A `shared` part of memory can change at any time, so a read of it may give any value that the conditions
  of the claim allow. Reads and writes of it have the same address, size and value on both sides, in the same order. A
  read that is left out makes a difference, and so do two writes that are joined. A claim can say that a device
  answers: a certain bit is one after at most `n` reads.
- **Interrupts and DMA.** Memory that an interrupt handler or a device can change by itself is `shared`, too. An
  instruction that switches interrupts on or off is an event.
- **Timing** is outside of every verdict.

## Places in the code

The place of an instruction in the code is its number in the list, counted from 0. In RISC-V code an entry has 16 or 32
bits, and in Arm code 16. What `show` and the answers print counts instructions from 1.

In Arm code a branch counts entries, so the model adds its offset to the place. All covered instructions have one
entry, and a branch into the second entry of a 32-bit instruction is [refused](cortex-m.md#branches).

The rest of this section is about RISC-V. To find where a branch leads, the model adds up the sizes of the entries
before it.

- A branch must lead to the start of an entry. Code that gets anywhere else, such as into the middle of a 32-bit
  instruction, gets no verdict.
- A 16-bit entry that is covered means one of the 32-bit instructions of the model.
- In a claim file the processors `"rv32i"` and `"rv32im"` have 32-bit entries only, `"rv32ic"` and `"rv32imc"` have both
  kinds. A claim about code without 16-bit entries is the same claim with and without the `c`.
- In code that has only 32-bit entries, every entry starts at a multiple of four bytes. A branch to any other address is
  refused, as RV32I needs it. The model takes no setting for this, so none can be left out by mistake.
  [`Tests/Compressed.lean`](../../Tests/Compressed.lean) proves where branches lead in such code.
- In a binary file nothing marks where an instruction starts. It is read from the front, and the lowest two bits of each
  halfword (16 bits) tell the size. If data stands between instructions, the entries after it can begin at the wrong
  places. Each entry has the bytes that stand at its place, so what the model says about it stays right.
- The checkers go through the list from its start to find where a branch leads, once for each branch that is followed.
