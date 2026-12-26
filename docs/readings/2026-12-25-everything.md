# Everything that verdicts rest on

Read on 2026-12-25 by an AI agent (gpt-6.1-terra):

- `b1a2f7996232` `Main.lean`
- `4fd812c3f021` `Matchmark/Certificate.lean`
- `6dc34ccabd63` `Matchmark/Cli.lean`
- `e81507618554` `Matchmark/Trusted/Challenge.lean`
- `147011605ed3` `Matchmark/Trusted/Claim.lean`
- `b7556f512ad2` `Matchmark/Trusted/ClaimFile.lean`
- `9c74a2f93759` `Matchmark/Trusted/Judge.lean`
- `0a69a47a9ab1` `Matchmark/Trusted/Project.lean`
- `9aee3e361060` `Matchmark/Trusted/RV32.lean`
- `67dcc138cdeb` `lean-toolchain`
- `f6a48c5ea42d` `tools/audit.lean`

They compared the instructions of the model with the
[RISC-V manual](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html) and followed claims
from the file to the statement, the judge and the printed answer, for new proofs and for certificates.

They found three ways to a wrong answer:

- A return to an address that is not a multiple of four works in the model, but is an error on a
  processor without compressed instructions. Two pieces of code that both end with this error came out
  as `different`.
- For a certificate that names a register twice, the input that was printed did not show a difference.
- Somebody who puts another program called `lake` in the place of Lean's can make Matchmark say
  anything.

[Pull request 16](https://github.com/Runitupshawty/matchmark/pull/16) repairs the first two, and
[another agent](2026-12-25-steps-and-returns.md) read that. So `Cli.lean`, `Claim.lean`, `Judge.lean` and
`RV32.lean` never came to `main` in the versions above. The third holds for every program that starts
another one, and is now among the things that you
[have to trust](../trusted-base.md#the-rest-of-the-computer).

Not tried: every instruction word, unusual environment settings, a computer that runs out of memory or
disk space, and the insides of the proof checkers.
