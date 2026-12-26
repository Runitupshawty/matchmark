# Where code returns to, and what is printed about a difference

Read on 2026-12-25 by an AI agent (gpt-6.1-terra) that had written none of it:

- `3c6246945f70` `Matchmark/Cli.lean`
- `bd53da4f16dc` `Matchmark/Trusted/Claim.lean`
- `a04b5fa53dcb` `Matchmark/Trusted/Judge.lean`
- `65a622486970` `Matchmark/Trusted/RV32.lean`

This version repairs what [the first reader](2026-12-25-everything.md) found. The questions were:

- Can a verdict be wrong for a processor on which a return to some addresses is an error? No.
  `different` needs a return to a multiple of four on both sides. For `equivalent`, both sides return to
  the same address, so both end with the error or neither does.
- Can an input be printed that does not show the difference? No. The input is checked for registers
  that are named twice, a value for `x0`, the conditions, both return addresses and a real difference,
  and the values that are printed come from the model.
- Can there be a verdict if a proof checker is missing or says no? No. All six are asked for by name,
  and they all get the same proof. This was compared with the source of the judge in Lean 4.37.1.
- Can an answer that is no verdict end with the exit code of one? No. `unknown` and `rejected` end
  with 2 and errors with 3.

Tried: a claim with an odd return address, and certificates that were changed to name a register twice,
to give `x0` a value, to show equal results, to return to an address that is not a multiple of four and
to break a condition of the claim. All of these were rejected.

Not tried: real processors.
