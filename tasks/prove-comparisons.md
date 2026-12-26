---
title: Prove claims that use slt and sltu
milestone: 2
order: 10
status: open
needs:
size: medium
touches: Matchmark/Prove/Sat/Compare.lean, Matchmark/Prove/Sat/Operations.lean, Matchmark/Prove/Library.lean, Tests/Equivalent.lean, examples
check: tools/check.sh
---

## Goal

The proofs that use a SAT solver's steps cover sums, differences and the bitwise operations
([how they work](../docs/how-it-works.md#proofs-from-a-sat-solver)). Add `slt` and `sltu`. With their
constant forms `slti` and `sltiu` this covers every comparison that RV32I can calculate.

## Done when

- `opFamilies` gives clauses for `.slt` and `.sltu`, and `opFamilies_hold` proves that they are true.
- New claims in the `proved` list of `Tests/Equivalent.lean` use each of the two, once with a
  constant and once with equal numbers on both sides of the comparison. One of them compares signed
  numbers by flipping the highest bit of both and using `sltu`.
- The examples `max-unsigned` and `sign` are `equivalent`, or the pull request says what is still
  missing for them. `python3 tools/examples.py record` has written the table down again.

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
`Matchmark/Prove/Library.lean`. The task `prove-shifts` adds shifts to the same tables in
`Operations.lean`. Whoever is second keeps both.

An attempted implementation established the two comparison identities below, but its proofs used
`bv_decide`. In this Lean version that tactic introduces native-evaluation axioms, so the audit and
judge reject the result. Do not use it for these lemmas; they need kernel-checked proofs.

- Unsigned: `a.ult b` equals the majority of bit 31 of `a - b`, bit 31 of `b`, and bit 31 of
  `carries (a - b) b`.
- Signed: `a.slt b` equals the majority of bit 31 of `a`, the opposite of bit 31 of `b`, and bit 31
  of `carries (a - b) b`.

The experimental clause generator and wiring built, but were removed because their proofs depended
on those axioms. The complete tests and examples were not verified.
