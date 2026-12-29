---
title: Let a claim say what a part of memory holds
milestone: 3
order: 131
status: done
needs: calculated-addresses
size: medium
touches: Matchmark/Trusted/Claim.lean, Matchmark/Trusted/ClaimFile.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Show.lean, Matchmark/Prove, Tests, docs/claim-file.md, docs/trusted-base.md
check: tools/check.sh
---

## Goal

Code with a constant table, such as a table for CRC-32, is right only because the table has the right numbers. A claim
file can say which numbers a part of memory holds when the code is entered. Then only inputs with these numbers count.

## Done when

- In format 2 a part of memory can have the key `holds`: a list of words as strings, such as `"0xedb88320"`, or
  `{"file": "table.bin"}`. The words are stored with their lowest byte first. The numbers have to fill the part
  exactly, and any other length is refused with a message that names both lengths.
- `Claim.Allows` covers it, so `equivalent` and `different` are about inputs with these numbers only. `matchmark show`
  and the answers say that the part holds given numbers, and how many bytes they are.
- A pair that differs only for another number in the table is not `different`. A pair that differs for the given numbers
  is, and the input in the answer has them. The judge checks both on claims with and without `holds`.
- Two parts that overlap and hold different numbers in a common byte allow no input. Such a claim gets no verdict, and
  the reason says that no input counts.
- A pair that is the same only because of the numbers gets `unknown`. A pair that is the same for all numbers still
  gets `equivalent`.
- Claims without `holds` have the statement that they have now, and all recorded answers stay the same.

## Notes

`Claim.Allows` takes registers, and with this it takes the whole state at the start. `Cond.Holds` can stay as it is,
because descriptions of functions in `Matchmark/Trusted/Calls.lean` use it. A list of known bytes beside `memory`, empty
if it is not given, keeps the statement of other claims.

The search for differences puts parts far from each other and fills their bytes with trial numbers. Known bytes get
theirs instead, and it does not change them to make an input simpler. If a part with known bytes moves onto another
one, the input has to be checked again.

The search for a proof can leave out what it does not use: a proof for all numbers is one for these numbers.
[prove-known-memory](prove-known-memory.md) uses them.
