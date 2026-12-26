---
title: Describe a run as a chain of steps
milestone: 3
order: 10
status: done
needs:
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/Claim.lean, Matchmark/Prove/Sat/Check.lean, Matchmark/Prove/Symbolic.lean, Matchmark/Prove/Equivalent.lean, Matchmark/Prove/Different.lean, Matchmark/Prove/Library.lean, Matchmark/Cli.lean, Tests, docs/how-it-works.md, docs/claim-file.md
check: tools/check.sh
---

## Goal

Today `run` goes through the list of instructions once, from the first to a `ret` at the end. Replace it
by single steps from one instruction to another, as [the design](../docs/design/beyond-straight-line.md#what-a-run-is) says. No
instruction is added yet. This is what branches, memory and loops build on.

## Done when

- `Matchmark/Trusted/RV32.lean` has `Next`, `step` and `Returns` in place of `run`, on registers alone.
- `Claim.Equivalent` and `Claim.Different` use `Returns`, starting at instruction 0. That no claim can
  get both verdicts is proved from the fact that a run has at most one result.
- Every example gets the same answer as before, and all tests pass. Code behind the first `ret` is
  never run, so it no longer prevents a verdict; the pull request names the tests that change because
  of this.
- New tests try to get a wrong verdict: code without a `ret`, code that runs past its end, and an
  instruction that the model does not cover before the `ret`. None gets one.

## Notes

These definitions and the two lemmas have been tried out and compile:

```lean
theorem Returns.unique (ha : Returns code a index r) (hb : Returns code b index r) : a = b

/-- Runs at most `n` instructions. -/
def runFor (code : List Word) : Nat → Nat → Regs → Option Exit
  | 0, _, _ => none
  | n + 1, index, r =>
    match step code index r with
    | none => none
    | some (.exit e) => some e
    | some (.at index r) => runFor code n index r

theorem returns_of_runFor (h : runFor code n index r = some e) : Returns code e index r
```

`unique` belongs to the trusted files, because the proof that the verdicts exclude each other needs it.
`runFor` is only for finding and computing, so it goes to `Matchmark/Prove/`. A proof of `different` computes
`runFor` for one input.

In `Check.lean`, `run_eq` is the only place that looks into `run`. A lemma with `Returns` in its place is
enough there.
