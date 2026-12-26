# memory-in-the-model

Read on 2026-12-26 by an AI agent (claude-sonnet-5-6):

- `d9ccd050d218` `Matchmark/Cli.lean`
- `ce484dde0cae` `Matchmark/Show.lean`
- `2d1124c9aa8a` `Matchmark/Trusted/Claim.lean`
- `035ca6f5a5f7` `Matchmark/Trusted/RV32.lean`

Compared the eight loads and stores with the RISC-V manual and 40,000 random cases from my own
simulator with the model (no differences), the old and new model on 300,000 words with no memory
parts, and 768 printed loads and stores with objdump. Claim files with reachable, unreachable and
one-sided accesses got no wrong verdict. One limit, on the safe side: in a part of 2^32 bytes or
more, an access that crosses the part's base is refused.
