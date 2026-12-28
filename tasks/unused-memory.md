---
title: Settle claims that name memory the code does not use
milestone: 3
order: 104
status: done
needs: memory-in-claim-files, prove-branches
size: small
touches: Matchmark/Prove/Run.lean, Matchmark/Prove/Input.lean, Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Sat/Paths.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Sat/Plan.lean, Tests/Input.lean, Tests/Different.lean, Tests/Equivalent.lean, docs/claim-file.md
check: tools/check.sh
---

## Goal

Without this task a claim that names parts of memory is `unknown`, whatever its code does, because the proofs only speak
about runs that may not use any memory. Let them speak about the parts that the claim names. This is the first step
towards [proofs for code with memory](../docs/design/beyond-straight-line.md#proofs-for-code-with-memory): after it,
loads and stores can be added to the steps without another change to what is proved.

## Done when

- A claim that names memory gets a verdict if neither side has a load or a store on its way. Tests have one
  that is `equivalent` and one that is `different`, and `matchmark recheck` accepts their certificates.
- If a side gets to a load or a store, the answer is `unknown`, and the reason names the instruction.
- `equivalent_of_derived` and `different_of_shows` hold for every claim. Neither asks that it names no memory.
- `docs/claim-file.md` says what `compare` does with such claims.

## Notes

`Gets` in `Matchmark/Prove/Sat/Paths.lean` and `runFor` in `Matchmark/Prove/Run.lean` have an empty list where
`Claim.Equivalent` has `c.parts s.regs`. They need the parts as an argument. `Gets` holds "for every memory". One fixed
state at the start is enough, and loads need that anyway.

A difference in a register is a difference, whatever the memory holds. So `shows` can keep comparing registers
only. The bytes of memory come with [try-inputs-with-memory](try-inputs-with-memory.md).
