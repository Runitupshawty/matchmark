# 8. Places count instructions, not halfwords

*Decided on 26 December 2026.*

Code with the [C extension](https://docs.riscv.org/reference/isa/unpriv/c-st-ext.html) mixes instructions
of 16 and of 32 bits. A *halfword* is 16 bits. The place of an instruction in the code stays its number in
the list, counted from 0. What changes is the list: each entry says whether it has 16 or 32 bits. To find
where a branch leads, the model adds up the sizes of the entries before it.

- A branch must lead to the start of an entry. Everything else, such as the middle of a 32-bit
  instruction, is not covered, and code that gets there never gets a verdict.
- A 16-bit entry that is covered means one of the instructions that the model already has.
- In a claim file the processors `"rv32i"` and `"rv32im"` have 32-bit entries only, `"rv32ic"` and
  `"rv32imc"` have both kinds. A claim about code without 16-bit entries is the same claim with and without
  the `c`.

## Why

- Nearly everything stays as it was: "the next instruction" is still the next number, and the proofs that
  go from one instruction to the next still hold. Only the rule for where a branch leads is new. For code
  of 32-bit instructions it gives the same places as before, and that is
  [proved](../../Tests/Compressed.lean).
- No setting says which processor a piece of code is for. In code of 32-bit entries every start is a
  multiple of four, so a branch to another address leads to no start and is refused, as RV32I needs it.
  A setting that somebody forgets to pass on could cause a wrong verdict.
- Other extensions, such as multiplication, concern what a 32-bit entry means. They have nothing to do with
  this.

## The other way

Places could count halfwords. Then a run could go on in the middle of a 32-bit instruction, as a real
processor does: it takes the second half for an instruction of its own. That would cover more code, but no
compiler makes such code on purpose. It would need a setting for RV32I, which must refuse these places,
and every proof about "the next place" would have to know the size of the instruction. Refusing is the safe
side: it can only turn an answer into `unknown`.

## What it does to claims and proofs

- Claim files with `rv32i` or `rv32im` mean what they meant.
- A certificate can only be checked with the version of Matchmark that made it, as
  [before](0004-certificates-are-data.md), because the model is part of the statement.
- To find where a branch leads, the checkers go through the list from its start. That takes longer for
  long code than a multiplication by four, but it is needed only once for each branch that is followed.
- In a binary file nothing marks where an instruction starts. It is read from the front, and the lowest
  two bits of each halfword tell the size. If data stands between instructions, the entries after it can
  begin at the wrong places. Each entry still has the bytes that stand at its place, so what the model
  says about it stays right. A branch to a place where no entry begins is refused.

## What would change the decision

Real code that jumps into the middle of its own instructions, or a proof that takes too long because of
the places of its branches.
