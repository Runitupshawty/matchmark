---
title: Follow a branch that could lead out of the code
milestone: 3
order: 125
status: open
needs: remove-tactic-search
size: small
touches: Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Paths.lean, Tests/Plan.lean, Tests/Equivalent.lean, docs/claim-file.md, docs/how-it-works.md
check: tools/check.sh
---

## Goal

A branch can go two ways. If one of them leads out of the code and an input gets to this branch, the answer is
`unknown` today, even if no input ever goes that way. An instruction that the model does not cover does no harm in
the same place. [Claim files](../docs/claim-file.md) have to explain this difference. Make it go away.

## Done when

- Code with a branch whose other way leads out of the code gets `equivalent` if both sides do the same and no
  input that counts goes that way. A test in `Tests/Equivalent.lean` has such a pair.
- The same pair with a condition left out, so that an input does go that way, does not get `equivalent`.
- If a test run leaves the code, the reason says so and names the input and the instruction.
- `docs/claim-file.md` and `docs/how-it-works.md` say how it is now.

## Notes

`Paths.step` in `Matchmark/Prove/Sat/Paths.lean` gives `none` for a branch if one of its targets is not in the
code. It could send that way to the index `code.length + 1` instead. That is where `Paths.giveUp` puts a place
that is given up. The solver then has to show that no run is there.

The proof should not need much. A run that leaves the code never returns, because `RV32.step` gives `none` for
it. So nothing has to be shown about its registers, and `Gets.nowhere` says that for this index. In
`Paths.step_holds` only the part about branches gets another case. `Run.stuck` in `Matchmark/Prove/Sat/Plan.lean`
has the reasons.
