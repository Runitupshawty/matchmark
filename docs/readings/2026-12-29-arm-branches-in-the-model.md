# arm-branches-in-the-model

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `33cef0f18183` `Matchmark/Cli.lean`
- `4b2729c8e42a` `Matchmark/Show.lean`
- `a5f30b6d64eb` `Matchmark/Trusted/Armv6M.lean`

Read each changed line of the three files. The 14 conditions, their order, and the bits of b<c>, b
and bx Rm are those of the manual: 1110, 1111, bx pc and bx with one of its lowest three bits set
have no meaning. A branch at place k leads to k + 2 + offset, with the sign of the offset, and to
nowhere if that is outside the code or the second half of a 32-bit instruction. A branch that is not
taken goes on with the next place. bx Rm returns only for an odd address and keeps the whole state.
Wrote a separate program from the encodings, not from the model, that runs Thumb code, and gave both
60,000 random pieces of code of 2 to 14 halfwords with random registers and flags: branches forwards
and backwards, returns through every register, loaded words, and halfwords outside of the model. All
results are the same: 19,804 returns with their target, registers and flags, 32,397 stops at the
same place, and 7,799 runs without an end after 300 steps. In Show.lean, armReached follows both
ways of each branch and visits each place once, so what it calls not run is what the model cannot
get to. Looked at the text for a loop, words between the instructions, branches out of the code, a
bl and an even lr. In Cli.lean the limit of steps only bounds the search for a difference to print.
A loop that starts with 1 in place of 0 is different and all checkers accept it; pairs with a branch
out of the code and with bx r0 are unknown and name the instruction.
