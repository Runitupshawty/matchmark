# What Matchmark is for

## Purpose

Machine code gets replaced all the time: old firmware is rewritten, a routine is made faster, a
compiler is updated, a bug in one corner is fixed. Then somebody has to know whether everything else
still does what it did. Matchmark answers that question with a proof wherever it can, and says so
where it cannot.

It is for people who maintain firmware, write compilers or optimize code by hand, and for AI agents
that do the same and whose work has to be checked by something other than another opinion.

## What it promises

1. **`equivalent` is never a guess.** Lean's proof checkers have accepted a proof of the exact
   statement. [Decision 2](decisions/0002-one-strict-meaning.md) says more.
2. **Finding and accepting are separate.** Anything may look for a proof: tactics, solvers, an AI.
   Only the judge says whether it is one.
3. **You can check it without us.** A certificate is a folder of plain files. Rechecking one needs
   Lean and no trust in whoever made it.
4. **The conditions are part of the answer.** Which inputs count, what is compared and what is taken
   for granted stand next to every verdict.
5. **It runs on your computer.** No account, no server, no code leaves the machine.
6. **What has to be trusted stays small enough to read.** [Here](trusted-base.md) is the list.

## What it is not

- Not a decompiler. It compares code; it does not explain it.
- Not a bug finder for a single program. If both sides have the same bug, they are equivalent.
- Not a safety certificate. A verdict says one exact thing about two pieces of code in a model of a
  processor. It says nothing about the hardware, the timing or the rest of the system.
- Not the first of its kind. [Prior art](research/prior-art.md) names the projects it learns from.

## Where the proof of concept stands

These are the requirements the project started with.

| Required | State |
|---|---|
| Two separately written pieces of code are compared | Yes: machine code, from assembly or from a compiler |
| Inputs and behaviour are specified exactly | Yes: a [claim file](claim-file.md), and `Claim.Equivalent` in Lean |
| Equivalence is proved for supported examples | Yes: most of the [examples](../examples/README.md) that do the same on both sides. Some that the model covers are still `unknown` |
| Real differences are found | Yes: in every example that has one, each with an input that shows it |
| An inconclusive result is reported as one | Yes: `unknown`, with the reason |
| Proofs can be checked independently | Yes: `matchmark recheck`, with the six proof checkers that come with Lean |
| Results can be reproduced | Yes: the Lean version is pinned, and GitHub repeats all examples after every change |
| Everything taken for granted is written down | Yes: in each certificate and in [what you have to trust](trusted-base.md) |

The [roadmap](roadmap.md) says what comes next.
