# known-memory

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `7602e28856eb` `Matchmark/Cli.lean`
- `0924486192ce` `Matchmark/Show.lean`
- `e00d471912f1` `Matchmark/Trusted/Challenge.lean`
- `c6099c634d5a` `Matchmark/Trusted/Claim.lean`
- `a193bc2f6ddc` `Matchmark/Trusted/ClaimFile.lean`

Read the whole change of Matchmark/Trusted/Claim.lean, Matchmark/Trusted/Challenge.lean,
Matchmark/Trusted/ClaimFile.lean, Matchmark/Cli.lean and Matchmark/Show.lean, together with the
changes of main that they were merged with. Wrote 3,000 random claims, 2,022 of them with given
numbers and many with parts at one place, to claim files and read them back: every claim came back
the same. For 150 of them the claim that the statement defines was compiled and is the claim that
was written. Checked Known.Holds by hand with a word whose bytes go past the last address: lowest
byte first, and one wrong byte makes it false. Ran nine claims through matchmark compare: a table
that makes the sides the same, tables that do not, numbers from a file, a missing file, too few
numbers, and parts that share a byte with the same and with different numbers, also at two
registers. Each answer was the right one, or unknown with the reason. The groups given numbers, text
for people, claim files, command, judge-calls, Arm instruction steps and search for differences in
memory pass.
