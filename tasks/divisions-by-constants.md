---
title: Prove divisions by a constant that became multiplications
milestone: 5
order: 99
status: open
needs: prove-products
size: medium
touches: Matchmark/Prove/Sat, Tests/Equivalent.lean, docs/how-it-works.md, docs/claim-file.md, docs/roadmap.md, examples
check: tools/check.sh
---

## Goal

Compilers replace a division by a constant: `x / 10` without signs is the upper half of `x * 0xcccccccd`, shifted to the
right by 3. With `-Os` they leave the division as it is. Matchmark should prove that both are the same.

## Done when

- `divu` by 10 and by 7 against what GCC makes of them with `-O2` is `equivalent`, and so is `remu` by 10.
- `div` by 2, 8 and 10 against the same is `equivalent`. The example `divide-by-two` gets this answer.
- A multiplier that is one too small, and a shift that is one too long, do not get `equivalent`.
- There is an example of a division by ten.

## Notes

`mulhu` and a shift by `s` calculate `x * m / 2^(32 + s)`. For a divisor `d` this is `x / d` for all 32-bit `x` if
`2^(32 + s) <= m * d <= 2^(32 + s) + 2^s`. That is a theorem about whole numbers, and `omega` or `Nat.div` lemmas should
prove it. The search only checks the two inequalities. Where the multiplier needs 33 bits, as for 7, compilers add `x`
once more and halve the sum so that nothing gets lost.

The other direction is easier: the search recognizes `mulhu` with a constant and a shift, looks for the divisor, and
gives the result the row that `divu` has.

A signed division rounds toward zero. For a power of two, compilers add `d - 1` to negative numbers first, and then
shift. For others they use `mulh` and subtract the sign.
