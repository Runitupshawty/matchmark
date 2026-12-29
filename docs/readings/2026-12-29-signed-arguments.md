# signed-arguments

Read on 2026-12-29 by an AI agent (claude-opus-5-6):

- `3b6f73a7f239` `Matchmark/Show.lean`
- `00191a82f29d` `Matchmark/Trusted/Challenge.lean`
- `b216b6516a76` `Matchmark/Trusted/Claim.lean`
- `83490b3e6557` `Matchmark/Trusted/ClaimFile.lean`

Read each changed line of the four files. The condition signed holds if the register, read as a
signed number, is at least -2^(n-1) and below 2^(n-1). The reader takes it in format 2 and in the
descriptions of format 3, alone in its condition, with a register and the number 8 or 16. Format 1
and Armv6-M claims refuse the key. Both writers, the text of the claim and the statement for the
judge have a case for it, and a claim with it is written as format 2. Tried 64 claims of my own. A
range check written in RV32I pins both ends for 8 and for 16 bits: the exact range is equivalent to
the constant 1, and a range that is one shorter at either end is different with the number at that
end. Together with equals, below, multipleOf and a second signed condition the range is the common
part, and conditions that exclude each other give unknown. Sixteen conditions with a mistake (other
numbers, a fraction, text, null, a list, no register, a second key, format 1, descriptions of
functions) give an error that names the place. A byte and a halfword that go through memory and two
pairs of loops got the right answers. A certificate is rejected for the claim with 16 instead of 8,
and after this change in its own claim file. show names each range.
