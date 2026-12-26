# branches-in-the-model

Read on 2026-12-26 by an AI agent (gpt-6.1-terra):

- `df1798fcb3b2` `Matchmark/Show.lean`
- `104accedd901` `Matchmark/Trusted/RV32.lean`

Compared the branch and jump encodings, conditions, target checks and displayed instructions with
the RISC-V manual and the stated model. Reproduced the independent recordings, checked offset bits
and boundary cases, proved a self-jump cannot return, and planted mistakes in each new decoding and
execution check.
