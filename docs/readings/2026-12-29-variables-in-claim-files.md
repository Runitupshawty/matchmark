# variables-in-claim-files

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `ad6185114606` `Matchmark/Cli.lean`
- `5ceda4c5205f` `Matchmark/Show.lean`
- `4a62ca3e3126` `Matchmark/Trusted/ClaimFile.lean`

Read each changed line of the three files. A claim with one of the new fields is a claim about moved
variables: loadAny, which the certificates and recheck --claim use, refuses it, and compare answers
unknown before it searches, keeps or judges anything. A claim without them, or with empty lists,
stays an ordinary claim with calls and the writer gives the same text for it. Wrote about 34 claims
that change one thing in the example of docs/claim-file.md and looked at the answer to each.
Refused, with the place named: a variable past the last address (one that ends at it is taken), a
byte shared with the first or last byte of code, also on the right side only (directly behind the
code is taken), an overlap of two variables on one side only (neighbours are taken), a named
function that begins in a data variable (taken in a code variable), address words that overlap, do
not fit or stand in a code variable, sizes that are zero, negative, fractional or too large, an
unknown kind or key, a name given twice, gp with one side, addressArgs that are not arguments,
addressResults that are not results, and the keys of claims with calls in format 2. An address word
at an odd byte is taken and shown. Without variables the same claim is different and all checkers
accept the proof. printable is the function that stood in Show.lean, moved without a change.
