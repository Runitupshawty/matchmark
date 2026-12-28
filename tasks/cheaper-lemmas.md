---
title: Make the lemmas behind every proof cheaper to check
milestone: 3
order: 126
status: open
needs: sums-in-any-order
size: small
touches: Matchmark/Prove, Tests
check: tools/check.sh
---

## Goal

Every `equivalent` should come sooner. For each claim, all proof checkers go through every lemma that the proof is
built on: about 2,500 theorems, some from Matchmark and some from Lean's library. For a short pair of functions that
is nearly all of their work. The smallest claims cost a checker 12 to 36 billion machine instructions.

## Done when

- The program in the notes prints at most 14,000 for the theorem `Matchmark.Prove.Sat.equivalent_of_derived`. With the
  proofs as they are, it prints 18,828.
- The proof checkers in the notes need fewer machine instructions for the claim `examples/negate`. The numbers from
  before and after stand in the pull request.
- The theorems that other files use say the same as before.
- Every claim in `examples/` and `benchmarks/` gets the same verdict as before.

## Notes

This file prints how much memory Lean's kernel asks for while it checks each theorem, in thousands of requests, with
the most expensive theorem first. That number roughly follows the time, and it is the same on every run. Run it with
`lake env lean --run FILE Matchmark.Prove.Sat.equivalent_of_derived`:

```lean
import Lean
import Matchmark.Prove.Sat.Check
open Lean

/-- Everything that the constants in `todo` are built on. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) (out : Array Name) : Array Name :=
  match todo with
  | [] => out
  | n :: rest =>
    if seen.contains n then closure env rest seen out else
    match env.find? n with
    | none => closure env rest (seen.insert n) out
    | some i =>
      let value := (i.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
      closure env ((i.type.getUsedConstants ++ value).toList ++ rest) (seen.insert n) (out.push n)

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let env ← importModules #[{ module := `Matchmark.Prove.Sat.Check }] {}
  let mut costs := #[]
  for n in closure env (names.map String.toName) {} #[] do
    let some (.thmInfo t) := env.find? n | continue
    let before ← IO.getNumHeartbeats
    let .ok _ := env.addDeclCore 0 0 (.thmDecl { t with name := `again ++ n }) none | throw (.userError s!"{n}")
    costs := costs.push ((← IO.getNumHeartbeats) - before, n)
  IO.println s!"{costs.foldl (· + ·.1) 0 / 1000} in {costs.size} theorems"
  for (cost, n) in costs.qsort (·.1 > ·.1) do
    IO.println s!"{cost / 1000} {n}"
```

- Matchmark's own lemmas are a little more than half of the sum. `Known.Holds.allFalse` and `Lit.Holds.lit` in
  [`Rows.lean`](../Matchmark/Prove/Sat/Rows.lean) and `ult_carry` in
  [`Compare.lean`](../Matchmark/Prove/Sat/Compare.lean) alone are a sixth.
- `omega` is slow to check if a goal has several variables together with `2 ^ 32`, `/` or `%`. A few steps with small
  lemmas, such as `Nat.mul_add_div`, `Nat.mul_add_mod` and `Nat.add_sub_cancel`, are fast.
- The two lemmas in `Rows.lean` calculate the row, the bit and the sign of a literal from its number. A lemma for the
  number `64 * row + bit` and one for `64 * row + 32 + bit` serve both.
- A lemma of Lean's library counts as soon as one proof uses it. `BitVec.shiftLeft_add`, for example, makes 635 of
  the 18,828. Another way to the same result can leave it out.
- `matchmark compare --fresh --certificate DIR examples/negate/claim.json` writes the proof to `DIR/proof.export`. The
  proof checkers read it one by one, in the environment of `lake env`:

  ```sh
  leanchecker --silent --from-export DIR/proof.export
  leanchecker-paranoid --silent --from-export DIR/proof.export
  lean4lean --import DIR/proof.export
  con-leche --jobs=1 DIR/proof.export
  con-ron --jobs=1 DIR/proof.export
  ```

  `/usr/bin/time -l` on macOS and `perf stat` on Linux count the machine instructions of such a command.
