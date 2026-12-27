# compressed-instructions

Read on 2026-12-27 by an AI agent (claude-sonnet-5-6):

- `ef2926165da9` `Matchmark/Show.lean`
- `e3ffd8a6bec0` `Matchmark/Trusted/Challenge.lean`
- `3d75bad51e11` `Matchmark/Trusted/Claim.lean`
- `32e54d7385a3` `Matchmark/Trusted/ClaimFile.lean`
- `8972a6db9310` `Matchmark/Trusted/RV32.lean`

Compared all 65,536 halfwords with a decoder written from the manual (no difference), ran 20,000
random programs on a byte-level machine of my own (no difference) and checked GCC's 16-bit and
32-bit builds of 24 functions with their one-bit changes against it (no contradiction); 312 runs for
a processor without M gave no verdict, 1,600 written claims read back the same, and 6 planted
mistakes were all noticed. For old answers, show matched origin/main on 60 examples and compare on
22 of the 60 (10 in all three formats, 12 in JSON only); the other comparisons were not run.
