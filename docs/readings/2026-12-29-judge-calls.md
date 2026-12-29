# judge-calls

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `cb44daef2ec9` `Matchmark/Certificate.lean`
- `6024407c8199` `Matchmark/Cli.lean`
- `14f99f9076fe` `Matchmark/Show.lean`
- `4e78f3287bcc` `Matchmark/Trusted/Calls.lean`
- `69154bd45806` `Matchmark/Trusted/Challenge.lean`
- `490f21330497` `Matchmark/Trusted/ClaimFile.lean`
- `c2fcd949faf6` `Matchmark/Trusted/Project.lean`

Read each changed line of these files, and Matchmark/Trusted/Calls.lean in full. The statement for a
claim with calls has every field of the claim, the judge gets Calls.lean only as one more file, and
a proof about calls gets its answer from the judge alone. The statement for a claim without calls is
as before. In Calls.lean only a sentence of the comment at the top is gone. Tried 3000 random claims
with calls, with names of quotes, backslashes, control characters, line separators and characters up
to 0x10ffff: 1922 were read back from their own claim file with all fields the same, and the other
1078 had a part that is apart from itself, which the reader refuses. For 150 of the 3000, Lean
compiled the statement, and the claim that it defines had the same numbers and names as the claim
that was written.
