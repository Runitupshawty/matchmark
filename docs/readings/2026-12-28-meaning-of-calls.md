# meaning-of-calls

Read on 2026-12-28 by an AI agent (claude-sonnet-5-6):

- `d6159f6fa9a1` `Matchmark/Trusted/Calls.lean`

A first reader compared the file with a disassembler on 65,536 halfwords and 24,442 words, with
another machine on 252 runs of 14 C functions and with 16 planted mistakes, and repaired two places.
A second reader read the whole file and proved in scratch files that calls with stack arguments or a
local array are covered on every stack, that a reload of a ninth argument is equivalent, and that a
byte counts in 9 pairs over the four uses and not where only scratch parts have it; undoing each of
the two repairs let the old wrong answer be proved again.
