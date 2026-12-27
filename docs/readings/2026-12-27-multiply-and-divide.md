# multiply-and-divide

Read on 2026-12-27 by an AI agent (claude-sonnet-5-6):

- `22ea274f8b66` `Matchmark/Certificate.lean`
- `0108a8c53989` `Matchmark/Cli.lean`
- `66ddc87bebd0` `Matchmark/Show.lean`
- `32616b93973a` `Matchmark/Trusted/ClaimFile.lean`
- `6db136310474` `Matchmark/Trusted/RV32.lean`

Compared the eight instructions with a Python version written from the manual in 67,200 runs, and
the decoder with origin/main's on 863,936 words: no mismatch, the M words were exactly those with
opcode 0x33 and funct7 1, and nothing else changed. No rv32i claim with one of the eight got a
verdict in more than 300 command runs (compare, show, recheck, kept proofs, certificates, binary
files, memory), 2,000 claims round-tripped, 96 made-up pairs gave no false equivalent or difference,
and six planted mistakes were all noticed. On 23 claims without the eight, compare matched
origin/main apart from a timing-dependent count of trial runs, but equivalent and different RISC-V
certificates written by origin/main are now rejected because the model changed.
