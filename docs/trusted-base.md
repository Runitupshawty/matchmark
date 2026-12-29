# What you have to trust

A verdict (`equivalent` or `different`) is a mathematical statement with a proof that has been checked. It is
only worth something if you trust what it is built on. This page lists all of that, and what you do not have
to trust.

## In short

If Matchmark says `equivalent`, then this is proved: for every input that meets your conditions, both pieces
of code run to their end in the processor model, return to the same address, and leave the same values in all
registers that you did not exclude, and the same memory bytes except those covered only by scratch parts
(parts of memory that the claim marks as not compared). At least one input must meet the conditions.
`different` means that one allowed input makes both sides return to aligned addresses and disagree on a
compared result.

To take this over to a real processor you have to believe four things:

1. The proof checkers of Lean, the language Matchmark is written in, do not all accept a false proof.
2. The processor model says what your processor does.
3. The files and lines listed below ask and answer the right question.
4. The claim is the question you mean, and its code is the code you run.

## The proof checkers

The judge is `lake comparator`, a part of Lean. It gets the statement and the proof, makes sure that the proof
is about this statement and uses no axioms (statements taken without proof) but Lean's three standard ones,
and has the whole proof gone through by six checkers: Lean's own kernel in two modes, which is written in C++,
`con-leche` and `lean4lean`, written in Lean, and `con-ron` and `nanoda`, written in Rust. If one of them says
no, there is no verdict. [Design](design/README.md#proofs) links to each of them.

The proof is handed over as data. Nothing from the search is ever built or run by the judge.

## The processor model

[`Matchmark/Trusted/RV32.lean`](../Matchmark/Trusted/RV32.lean) says in about 450 lines what each
instruction does and when code returns. It is written from the RISC-V manual. Every test run
[compares it with results recorded from objdump, QEMU and the official Sail model](model-check.md): objdump
is a disassembler, QEMU an emulator and Sail a formal description of the processor. That is testing, not
proof. Loads, stores and branches are compared with QEMU, not with Sail. That a number that is stored comes
back when it is read is proved in [`Memory.lean`](../Matchmark/Prove/Memory.lean).

The model leaves things out. Anything that would need them gets no verdict:

- calls, `auipc` and system instructions,
- jumps to an address in a register, except `ret`,
- floating-point and vector instructions,
- code that jumps into the middle of a 32-bit instruction.

The model always has the instructions that multiply and divide, and the 16-bit instructions of the C
extension that stand for an instruction it has anyway. Not every RISC-V processor has them, and a proof
about them says nothing about a processor without them. `Trusted/ClaimFile.lean` looks for them when it reads
a claim. For code that multiplies or divides there is no verdict if the name of the processor in the claim
has no `m`, as in `rv32i`. A 16-bit instruction is an error if the name has no `c`. All 65,536 halfwords are
compared with objdump: 16,384 of them are lower halves of 32-bit instructions, and the others are 16-bit
instructions. None is run on another model.

The model has loads and stores, with the lowest byte first. It covers them only in parts of memory that the
code may use, and only at an address that is a multiple of the access size. Each part starts at the initial
value of its register plus an offset, even if the code changes that register. A `read` part cannot authorize a
store; `write` and `scratch` parts can. A byte is excluded from the final comparison only if it belongs to at
least one part and every part containing it is scratch. All other bytes are compared, including bytes outside
every part and bytes shared by scratch and read or write parts. The judge can check a proof about all of this,
also where [the searches](claim-file.md#memory) find none. Memory is plain memory: devices, other threads,
interrupts, and code that changes itself are outside these verdicts.

A claim can give the numbers that bytes of memory hold when the code is entered (`holds` in the
[claim file](claim-file.md#given-numbers)). `Claim.Allows` takes the whole state at the start: the registers meet
the conditions, and each given byte holds its number. Byte `i` of a list is at the register's value at entry, plus
the offset, plus `i`. A word is stored with its lowest byte first. Without `holds` the list is empty, and the
statement is the same as for a claim that cannot give numbers.

The model covers conditional branches and jumps without a link. The search for a difference follows them
for a limited number of steps. The search for a proof that both do the same unrolls loops, also for a limited
number of steps. If some input needs more, there is no `equivalent`.

In one point RISC-V processors differ. Those without compressed (16-bit) instructions can only jump to a
multiple of four; for them a return to any other address is an error. In the model such a return succeeds.
The address that counts is the one that `ret` goes to: `ra` with its lowest bit cleared. So this is what
the verdicts mean for these processors:

- `equivalent`: if the code returns to an address that is not a multiple of four, both sides end with
  this error, and with the same values in the compared registers.
- `different`: nothing changes, because both sides return to a multiple of four for the input that is
  named.

And some things are outside of every verdict:

- how long the code takes and how much power it uses,
- what happens if something interrupts the code and changes its registers,
- faults in the hardware.

## Arm claims

An Armv6-M claim names two lists of halfwords (16-bit values), conditions on the initial
registers or flags, registers whose final values may differ, and whether to compare the final flags.
Conditions can give an exact register value, an unsigned upper bound, one register bit, or one flag.
`equivalent` requires at least one permitted initial state and, for every permitted state, both
runs must return to the same target and agree on the selected registers and flags. `different`
requires one permitted state where both return and their results disagree. The target is always
compared, even if the return register is excluded. The model does not return when the low bit of the
register that `bx` names, usually `lr`, is zero; the claim must state any condition on that bit itself.

The [Arm model](../Matchmark/Trusted/Armv6M.lean) covers only its listed calculation instructions, `b`,
`b<c>`, `bx Rm` and loads of words behind the code. Other memory, calls, interrupts, faults, timing, and exception
return are not modeled. The claim-file reader, `show`, the search and certificate recheck accept Arm claims. Testing
the model is not a proof that it matches hardware.

## The files and lines

| File | A mistake here would mean |
|---|---|
| [`Trusted/RV32.lean`](../Matchmark/Trusted/RV32.lean) | Verdicts about a processor that does not exist |
| [`Trusted/Armv6M.lean`](../Matchmark/Trusted/Armv6M.lean) | Arm verdicts about a processor that does not exist |
| [`Trusted/ArmClaim.lean`](../Matchmark/Trusted/ArmClaim.lean) | Arm verdicts mean something else than this page says |
| [`Trusted/Claim.lean`](../Matchmark/Trusted/Claim.lean) | `equivalent` and `different` mean something else than this page says |
| [`Trusted/Calls.lean`](../Matchmark/Trusted/Calls.lean) | Verdicts about [code with calls](design/calls.md) mean something else than that page says |
| [`Trusted/Variables.lean`](../Matchmark/Trusted/Variables.lean) | Verdicts about [code whose variables moved](design/moved-variables.md) mean something else than that page says |
| [`Trusted/ClaimFile.lean`](../Matchmark/Trusted/ClaimFile.lean) | Another question is answered than the one in your file |
| [`Trusted/Challenge.lean`](../Matchmark/Trusted/Challenge.lean) | Another statement is proved than the one for your question |
| [`Trusted/Project.lean`](../Matchmark/Trusted/Project.lean) | The judge works with other files or tools than it should |
| [`Trusted/Judge.lean`](../Matchmark/Trusted/Judge.lean) | A refusal is read as a yes |
| Parts of [`Cli.lean`](../Matchmark/Cli.lean) and [`Certificate.lean`](../Matchmark/Certificate.lean) | The wrong word is printed for what the judge decided |
| [`Show.lean`](../Matchmark/Show.lean) | The answer names other inputs, registers or instructions than those it is about |

In `Cli.lean` and `Certificate.lean` these definitions count: `Answer.verdict`, `judged`, `compare`,
`recheck`, `respond`, `verdictName` and `read`. `Show.lean` puts the question and the input into words. A
program that reads `--json` and brings its own claim file does not depend on it.

[An audit](../tools/audit.lean) keeps out Lean features that could hide something, and every change to
these files is read by a person or an AI agent who did not write it. [Readings](readings/README.md) says who
that was and what they checked.

## The rest of the computer

The operating system, the processor and the compiler that Lean brings along are taken for granted,
as with any program. So is the program `lake`, which runs the judge: Matchmark takes the one that it finds
through your `PATH` setting. Whoever can put another program in its place can make Matchmark say anything,
just as if they had replaced Matchmark itself. A certificate helps here: check it on another computer.
Windows by itself would look for a program in the current folder first. Matchmark does not. It takes `lake` only
from the folders in your `PATH` setting that do not depend on the current one, so a `lake.exe` that came along
with somebody's claim is not started.

`Trusted/Project.lean` limits how long a program that it runs may take. On Linux and macOS it stops the
process group; on Windows it uses
[taskkill](https://learn.microsoft.com/en-us/windows-server/administration/windows-commands/taskkill) with
`/T` to stop the process and its children. If Windows cannot stop a program that is still running, Matchmark
reports an error instead of a verdict.

## What you do not have to trust

- **The search.** `Matchmark/Prove/` may be wrong in any way. The worst outcome is an `unknown`, or
  a proposed proof that the judge refuses.
- **SAT solvers**, programs that the search asks to solve large puzzles of true and false. They only make
  suggestions.
- **The compiled lemmas (small theorems) in the [cache folder](how-it-works.md#how-long-it-takes).** Only the
  search uses them. The judge gets the lemmas as part of the proof and checks them again.
- **The [kept proofs](how-it-works.md#kept-proofs) in the [cache folder](how-it-works.md#how-long-it-takes).**
  Each one goes through the judge again, with the claim of the current call.
- **Whoever made a certificate.** `recheck` reads only the claim, the verdict and the proof, and
  judges them again.
- **Whoever wrote the code or this project's changes, human or AI.** What counts is the proof and the
  lines above.
