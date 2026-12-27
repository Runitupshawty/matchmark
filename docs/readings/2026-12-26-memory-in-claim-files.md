# memory-in-claim-files

Read on 2026-12-26 by an AI agent (claude-opus-5-6):

- `20d10acbd893` `Matchmark/Certificate.lean`
- `261f17a176e2` `Matchmark/Show.lean`
- `8159fe9dcfc4` `Matchmark/Trusted/Challenge.lean`
- `ece1a4b22f8e` `Matchmark/Trusted/Claim.lean`
- `5ca33de8ba28` `Matchmark/Trusted/ClaimFile.lean`

Every change since the last reading of these files: the two new conditions, parts of memory in claim
files, the statement that is written from them, and what is printed. Tried with programs of my own:
3,000 claim files made at random with memory and conditions, compared with what a separate Python
program says they mean, read back from the text Matchmark writes, all the same; every choice of keys
in a condition in both formats and some 200 more broken files, all refused; 16,000 cases of both
conditions, with addresses that wrap around and parts of up to 2^32 bytes, against sets of addresses
counted out in Python, no difference; 300 written statements compiled again and compared with the
claim they came from. The printed text of a claim with four kinds of parts says what its file says.
Nothing was changed.
