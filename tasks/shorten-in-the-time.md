---
title: Shorten an example with calls within the time limit
milestone: 5
order: 97
status: open
needs: prove-calls
size: small
touches: Matchmark/Prove.lean, Matchmark/Prove/CallDifferent.lean
check: tools/check.sh
---

## Goal

When the trial runs find a difference between functions with calls, Matchmark takes numbers out of the example as long
as it still shows the difference. Each attempt runs both sides again. If the runs are long, this goes on far past
`--seconds`: with a loop in a function that draws a picture, `--seconds 3` had no answer after seven minutes.

## Done when

- `matchmark compare --seconds N` answers soon after N seconds, however long the runs are. The example may then have
  more numbers than it needs.
- A test has a claim with calls and a long loop, for which the shortening does not end in the time.
- Short examples stay as they are.

## Notes

`simplifyWhile` in `Matchmark/Prove/CallDifferent.lean` makes the attempts and does not look at the clock.
