# 1. Lean checks the proofs, not Rattle

*Decided on 25 December 2026.*

Matchmark's statements and proofs are written in [Lean 4](https://lean-lang.org/), and Lean's proof
checkers decide whether there is a verdict. [Rattle](https://github.com/anthropics/rattle) and its
proof assistant AnTT, the starting point of the idea for this project, stay in the plan for later.

## Why

- **It is a different question.** Rattle proves that a program does what the contract next to it
  says. Matchmark gets two pieces of machine code, and usually nobody ever wrote down what either of
  them should do. The comparison would have to be built on top of Rattle in any case.
- **The first targets are small embedded processors.** Rattle supports
  [only x86-64 Linux](https://github.com/anthropics/rattle/blob/3237c1496/rattle/README.md#limitations).
- **A verdict should rest on as little as possible.** Rattle's authors describe their own limits
  [very openly](https://github.com/anthropics/rattle/blob/3237c1496/rattle/docs/THREAT_MODEL.md): the
  proof checker is new and nobody has read it line by line, it has accepted false statements because
  of stale files, and the part that reads the source silently misreads some programs.
- **Lean brings independent checkers along.** Every proof here has to pass
  [Lean's own checker](https://github.com/leanprover/lean4), [nanoda](https://github.com/ammkrn/nanoda_lib),
  [lean4lean](https://github.com/digama0/lean4lean), [con-leche](https://github.com/leanprover/con-leche)
  and [con-ron](https://github.com/leanprover/con-ron). For con-leche there is a public proof, itself
  checked by Lean, that it never accepts a proof of a falsehood. con-ron carries that proof over to a
  version in another programming language.
- **Lean has what this work needs:** procedures that decide questions about machine words
  (`bv_decide`), other people's processor models ([prior art](../research/prior-art.md)), and years
  of public proofs that people and AI models can learn from.

## What speaks against it

Rattle already connects a way to reason about programs, a model of x86-64 and Linux, and a proved
compiler down to the bytes of the executable. Nothing in Lean offers all of that in one piece. If the
goal were to write new proved programs for Linux, Rattle would be the better start.

## What Rattle is still good for

- Its [model of x86-64](https://github.com/anthropics/rattle/blob/3237c1496/x86-model/x86/README.md)
  also exists in Lean, so it can become the base for comparing x86-64 code.
- AnTT can recheck translated Lean proofs. That would be one more independent checker.
- A replacement for old firmware could be written in Rattle, proved there against a contract, and
  compared with the old code here.

## What would change the decision

Rattle targets for small embedded processors, a checker that has been in use and under attack for
years, and a worked example that compares two given pieces of machine code and binds the proof to
their bytes. [Rattle and AnTT](../research/rattle-and-antt.md) has the details.
