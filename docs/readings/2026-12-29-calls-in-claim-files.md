# calls-in-claim-files

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `69d1a945765b` `Matchmark/Cli.lean`
- `a1a695593c2d` `Matchmark/Show.lean`
- `78566cba5925` `Matchmark/Trusted/ClaimFile.lean`

Read each changed line of the three files, and Builds.lean where a function moved from it to
Show.lean. No code can take a claim with calls for one without: ClaimFile.load gives it a type of
its own, and loadAny, which recheck, certificates and kept proofs use, throws. compare answers
unknown for it before any search, and formats 1 and 2 are read by the same code as before. Compared
the fields that the reader fills with Matchmark/Trusted/Calls.lean. Tried 54 files with show, and 45
of them with compare --json: every field missing, unknown or of a wrong type, pieces that touch,
overlap, are empty or end at the last address and behind it, named functions inside of the code or
with a name or address used twice, addresses that are odd or not a multiple of four with and without
16-bit instructions on both sides, names with line breaks and backquotes, other formats and
processors. show printed the names, addresses, registers and memory of the file, compare always
answered unknown with exit code 2, and each refusal named the place in the file and had exit code 3.
An earlier version took addresses that are not a multiple of four without 16-bit instructions; this
one refuses them.
