# What Matchmark is for

## Purpose

Machine code gets replaced all the time: old firmware is rewritten, a routine is made faster, a compiler is
updated, a bug in one corner is fixed. Then somebody has to know whether everything else does what it did.
Matchmark answers that question with a proof wherever it can, and says `unknown` where it cannot.

It is for people who maintain firmware, write compilers or optimize code by hand, and for AI agents that do the same
and whose work has to be checked by something other than another opinion.

## What it promises

| Promise | How it is kept |
|---|---|
| **`equivalent` is never a guess** | Lean's proof checkers have accepted a proof of the exact statement. [One refusal](design/README.md#proofs) is enough for `unknown` |
| **Finding and accepting are separate** | Anything may look for a proof: a solver, an AI, a person. Only the judge says whether it is one |
| **Anyone can check an answer** | A [certificate](certificate.md) is a folder of plain files. Rechecking one needs Lean, and no trust in whoever made it |
| **The question is exact** | A [claim file](claim-file.md) names both pieces of code, the inputs that count and what is compared |
| **The conditions are part of the answer** | Which inputs count, what is compared and what is taken for granted stand next to every verdict |
| **It runs on your computer** | No account, no server, and no code leaves the machine |
| **What has to be trusted is small enough to read** | [This page](trusted-base.md) lists all of it |
| **Results can be reproduced** | The Lean version is pinned, and GitHub repeats all [examples](../examples/README.md) after every change |

## What it is not

- Not a decompiler. It compares code; it does not explain it.
- Not a bug finder for a single program. If both sides have the same bug, they are equivalent.
- Not a safety certificate. A verdict says one exact thing about two pieces of code in a model of a processor. It says
  nothing about the hardware, the timing or the rest of the system.
- Not the first of its kind. [Prior art](research/prior-art.md) names the projects it learns from.
