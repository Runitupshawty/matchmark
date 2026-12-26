# 4. A certificate is data, never a program

*Decided on 25 December 2026.*

A certificate is a folder with the claim, the verdict and the finished proof in Lean's
[export format](https://github.com/leanprover/lean4export). It holds no source code. `recheck` writes
the statement again from the claim, and asks Lean's checkers whether the proof in the folder proves
that statement. Nothing from the folder is ever built or run.

## Why

- Certificates come from other people. Building a Lean file can run any program on the computer that
  builds it, so a certificate with Lean files could do harm just by being checked.
- The statement never comes from the certificate, so a certificate cannot smuggle in an easier one.
- It is a small thing to get right: three files, one of them written by Lean itself.

## What it costs

- The proof files are big, 4 to 8 megabytes for a handful of instructions, because they contain
  everything from Lean's library that the proof uses.
- A certificate can only be checked with the same version of Matchmark and of Lean. The processor
  model is part of the statement, and Lean's library is part of the proof.

## What would change the decision

A proof format that is smaller and stays valid from one Lean version to the next.
