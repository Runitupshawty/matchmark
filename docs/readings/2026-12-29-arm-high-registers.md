# arm-high-registers

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `7355c2370d44` `Matchmark/Show.lean`
- `8e1f185d38be` `Matchmark/Trusted/Armv6M.lean`

Read the whole change of the trusted files, Matchmark/Trusted/Armv6M.lean and Matchmark/Show.lean,
against the encodings and the rules for sp and lr in the Armv6-M manual as the pages give them.
Decoded all 65,536 words and compared them with a fresh objdump listing: the 451 words that are mov
or add with registers up to r14, or nop, agree in name and registers, and no form with pc and no
other hint is decoded. Ran twelve claims through matchmark compare and three through matchmark show:
lr saved and put back, lr not put back, lr listed under mayDiffer, an even lr written by the code,
sp with and without its two conditions, sums into high registers, both kinds of nop, and pc. Each
answer was the right one, or unknown with the reason. Ran the Arm test groups, text for people,
claim files and command.
