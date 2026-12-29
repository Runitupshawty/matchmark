---
title: Prove a sum taken forward against one taken backward
milestone: 3
order: 144
status: done
needs: loops-in-step-from-the-search
size: medium
touches: Matchmark/Prove/Loops.lean, Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Loops.lean, examples
check: tools/check.sh
---

## Goal

`matchmark compare` should answer `equivalent` for a loop that adds up a buffer forward and one that adds it up
backward. No sum on the way is equal, so each loop is connected with `wordsSum`, as in
[the design](../docs/design/beyond-straight-line.md#where-functions-are-defined).

## Done when

- `examples/sum-forward-backward` has the claim of `forwardBackward` in `Tests/Loops.lean`, and `matchmark compare`
  on it prints `equivalent` with a proof that the judge accepts.
- When no register is equal across the sides at the starts, the search compares each side's sum with `wordsSum` at
  the counter and with the total less `wordsSum`.
- The same example with the backward loop reading one word too far is not `equivalent`.

## Notes

`wordsSum` and `wordsSum_succ` are in `Matchmark/Prove/Loops.lean`. The solver gets a row for each `wordsSum` it
needs, and the clauses of an addition that `wordsSum_succ` stands for.
