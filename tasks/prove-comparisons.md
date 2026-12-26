---
title: Prove claims that use slt and sltu
milestone: 2
order: 10
status: done
needs:
size: medium
touches: Matchmark/Prove/Sat/Compare.lean, Matchmark/Prove/Sat/Operations.lean, Matchmark/Prove/Library.lean, Tests, examples, docs/how-it-works.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

The proofs that use a SAT solver's steps cover sums, differences, shifts and the bitwise operations
([how they work](../docs/how-it-works.md#proofs-from-a-sat-solver)). Add `slt` and `sltu`. With their
constant forms `slti` and `sltiu` this covers every comparison that RV32I can calculate.

## Done when

- `opFamilies` gives clauses for `.slt` and `.sltu`, and `opFamilies_hold` proves that they are true.
- New claims in the `proved` list of `Tests/Equivalent.lean` use each of the two, once with a
  constant and once with equal numbers on both sides of the comparison. One of them compares signed
  numbers by flipping the highest bit of both and using `sltu`.
- The examples `max-unsigned` and `sign` are `equivalent`, or the pull request says what is still
  missing for them. `python3 tools/examples.py record` has written the table down again.
- `Tests/Equivalent.lean` and `Tests/Cli.lean` still have a claim that holds but gets no proof. Today
  this is `Samples.larger`. A claim that needs a limit can take its place.
- `docs/roadmap.md` no longer lists comparisons as missing.

## Notes

Three new rows are enough: the result, `a - b`, and the carries of `(a - b) + b`. The sum is described
by `adderFamilies`, as for `.sub` today.

Write `d`, `y` and `c` for bit 31 of `a - b`, of `b` and of the carries. The carry out of bit 31 is one
if at least two of the three are one, and that is exactly the case if `a` is below `b` as unsigned
numbers. `BitVec.carry_succ` and `BitVec.ult_eq_not_carry` are close to this in Lean's library.

For signed numbers, the result is one if at least two of these are one: bit 31 of `a`, the opposite
of `y`, and `c`. This is the same as flipping the highest bit of both numbers and comparing them as
unsigned ones.

"At least two of three" is six clauses, and here each family has `count := 1`. The other 31 bits of
the result are zero: `{ row := z, zeros := 0xfffffffe#32 }`.

Put the clauses and their proof in a new file `Matchmark/Prove/Sat/Compare.lean` and add it to `files` in
`Matchmark/Prove/Library.lean`. `Sum.lean` and `Shift.lean` show how such a file looks.

`bv_decide` proves such facts at once, but it cannot be used here: it makes Lean trust its compiler, and
the audit and the judge refuse that. This way leads to a proof for unsigned numbers without it. Let `d`
be `a - b`, so that `d + b = a`. Then `a` is below `b` exactly if `d.toNat + b.toNat` is at least 2^32
(`BitVec.toNat_sub` and `omega`), and that is `BitVec.carry 32 d b false`. `BitVec.carry_succ` turns it
into "at least two of three" for bit 31. The proof for signed numbers starts from `BitVec.slt_eq_ult`.
