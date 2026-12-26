---
title: Prove claims that use shifts
milestone: 2
order: 20
status: open
needs:
size: medium
touches: Matchmark/Prove/Sat/Shift.lean, Matchmark/Prove/Sat/Operations.lean, Matchmark/Prove/Library.lean, Tests/Equivalent.lean, Tests/Samples.lean, Tests/Cli.lean, examples
check: tools/check.sh
---

## Goal

Add `sll`, `srl` and `sra` to the proofs that use a SAT solver's steps ([how they
work](../docs/how-it-works.md#proofs-from-a-sat-solver)). One design covers shifts by a constant and
shifts by a register.

## Done when

- `opFamilies` gives clauses for `.sll`, `.srl` and `.sra`, and `opFamilies_hold` proves that they
  are true.
- New claims in the `proved` list of `Tests/Equivalent.lean` use each of the three, by a constant and
  by a register, also with amounts of 0, 31 and more than 31 in the register.
- The examples `absolute` and `byte-swap` are `equivalent`, or the pull request says what is still
  missing for them. `python3 tools/examples.py record` has written the table down again.
- The pull request says how long the solver and Lean's kernel take for a claim with one shift by a
  register on each side.

## Notes

Shift in five stages. Stage `k`, for `k` from 0 to 4, moves by `2^k` if bit `k` of the amount is one and
changes nothing otherwise. The new rows are the result and what comes out of the first four stages,
so `opSize` is 5. The model uses only the low five bits of the amount, and so do the stages.

The clauses of one stage with input row `u`, output row `w` and `s = 2^k`, for a shift to the left:

- bit `k` of the amount is one: `w` at bit `i + s` is `u` at bit `i` (two families with
  `count := 32 - s`), and the lowest `s` bits of `w` are zero (one family with `count := s`),
- it is zero: `w` is `u` (two families with `count := 32`).

The bit of the amount goes into `fixed` and the others into `moving`. For shifts to the right it is
the other way around. `sra` fills up with bit 31 of `u`, which also goes into `fixed`.

With a constant amount nothing special is needed, because the bits of its row are known.

To prove that the five stages together are the shift: `(b &&& 31#32).toNat` is the sum of `2^k` over the
bits `k < 5` that are one in `b`, and Lean's library has `BitVec.shiftLeft_add` and similar lemmas. Going
through all 32 amounts is fine too.

`Samples.absolute` is a sample for "holds, but there is no proof yet" in `Tests/Equivalent.lean` and
`Tests/Cli.lean`. Now it is proved, so move it to `proved`. For the test of the command line use code
that the model does not cover, such as `mul a0, a0, a1` (`0x02b50533`). For the group `solved`, use a
claim with a condition `.below` that the tactics cannot prove, or drop the group if there is none.

Put the clauses and their proof in a new file `Matchmark/Prove/Sat/Shift.lean` and add it to `files` in
`Matchmark/Prove/Library.lean`. The task `prove-comparisons` adds comparisons to the same tables in
`Operations.lean`. Whoever is second keeps both.

### Attempt notes

Lean's `BitVec.shiftLeftRec_eq`, `BitVec.ushiftRightRec_eq`, and
`BitVec.sshiftRightRec_eq` express exactly the five stages needed here. The saved attempt
contains kernel-checked lemmas in `Shift.lean` relating these recurrences at stage 4 to the
three shifts masked by 31. The clause families, their soundness proofs, integration, and
register-shift regression cases remain to be written. The new file is not yet imported.

Two constant-shift candidates, shifting left once versus doubling and shifting left then right
versus clearing the top bit, already pass with the existing tactics; neither demonstrates the
missing SAT support. A useful regression should force the SAT path.
