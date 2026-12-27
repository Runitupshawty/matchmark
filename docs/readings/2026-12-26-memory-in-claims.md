# memory-in-claims

Read on 2026-12-26 by an AI agent (claude-sonnet-5-6):

- `8cb55bdd5bc7` `Matchmark/Trusted/Challenge.lean`
- `bc6ab48a78d3` `Matchmark/Trusted/Claim.lean`

Compared parts, accesses and excluded bytes with a model written from the documents on 20,000 random
cases, compiled 360 written statements back to the same claim, and proved that an empty memory list
means the same as before. Hand proofs refute the wrong verdicts I tried and accept a stack frame,
and the judge refused every changed claim. Two planted mistakes that no test noticed now have tests.
