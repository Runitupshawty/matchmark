---
title: Tell the solver about the bits of a product with a constant
milestone: 5
order: 98
status: open
needs: prove-products
size: medium
touches: Matchmark/Prove/Sat/Operations.lean, Matchmark/Prove/Sat/Step.lean, Tests/Equivalent.lean, docs/how-it-works.md, docs/roadmap.md
check: tools/check.sh
---

## Goal

`(x * 3) & 1` and `x & 1` are the same, and so are `x * 3 < 10` and `x < 4` for small `x`. Matchmark should settle such
claims. A product with a constant [has a total, and no clauses](../docs/how-it-works.md#products-and-quotients), so the
solver knows nothing about its bits.

## Done when

- The two pairs above are `equivalent`, and a pair with another constant is not.
- A pair of products that the total settles does not get more clauses than before.
- `docs/how-it-works.md` says how many rows such a product takes.

## Notes

A product with a constant is a sum of shifted numbers, one for each one bit of the constant, or for each run of one bits
two, with a difference: `x * 15` is `(x << 4) - x`. Each sum takes a row and clauses, as `add` does. The rows of a step
are fixed by the instruction (`opSize`), so a `mul` needs enough of them for the worst constant, or the search has to
leave products with too many one bits alone.

The clauses are only needed if something asks for a bit of the product. If the product only goes into sums and is
compared, the total is enough.
