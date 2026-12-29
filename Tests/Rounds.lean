/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Rounds
import Matchmark.Trusted.Judge
import Tests.InStep

/-!
Loops in step proved by the SAT solver: the start, a round and the finish are each a problem, and the judge has to
accept the proof from their contradictions.
-/

namespace Tests.Rounds

open Matchmark Matchmark.RV32 Matchmark.Prove Matchmark.Prove.InStep
open System (FilePath)

/-- The statement for `registers-only`: `t1` and `a6` count the rounds, and the sums in `t0` and `a7` are the same. -/
def registersOnly : Statement where
  rounds := 11#5
  facts := [.linear false 6#5 { perRound := 1#32 }, .linear true 16#5 { perRound := 1#32 }, .same 5#5 17#5]
  sameMemory := false
  leftWritten := [5#5, 6#5]
  rightWritten := [16#5, 17#5]

/-- What the judge says about the solver's proof from a statement. -/
def judged (dir : FilePath) (c : Claim) (st : Statement) (leftHead rightHead : Nat) : IO String := do
  let some start := MemoryDifferent.allowed c | return "no input counts"
  let w ← Workshop.setUp dir c
  match ← Rounds.proveWith w st leftHead rightHead start 300 with
  | .error e => return s!"no proof: {e}"
  | .ok file => return Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge c .equivalent file)

/-- What the judge says about the solver's proof from the statement the search finds. -/
def found (dir : FilePath) (c : Claim) : IO String := do
  let (left, right) ← match loops c with
    | .ok s => pure s
    | .error e => return s!"not covered: {e}"
  match Statement.find c left right with
  | .error e => return s!"no statement: {e}"
  | .ok st => judged dir c st left.head right.head

/-- Pairs with loads and without stores, which the solver proves from the statement found. -/
def loadPairs : List String := ["other-registers", "count-down", "bytes", "halfwords", "double-sum", "given-numbers"]

/-- The proofs the judge has to accept: a name, and what the judge says. -/
def proofs (dir : FilePath) : List (String × IO String) :=
  [("registers only, the statement given", do
      judged (dir / "given") (← Tests.InStep.pairClaim "registers-only") registersOnly 2 2),
    ("in step, the statement found", found (dir / "in-step") Tests.Loops.inStep)] ++
  loadPairs.map fun name => (s!"{name}, the statement found", do found (dir / name) (← Tests.InStep.pairClaim name))

/--
Proofs that must not come about, with what stops each. The claims and statements are those of `registers-only` and
`other-registers` with one thing changed.
-/
def refused (dir : FilePath) : IO (List (String × String × IO String)) := do
  let c ← Tests.InStep.pairClaim "registers-only"
  let given := registersOnly
  let mayFail (part : String) := s!"the SAT solver found that the statement may not hold for the {part}"
  let from' (name why : String) (c : Claim) (st : Statement) := (name, why, judged (dir / name) c st 2 2)
  let loads ← Tests.InStep.pairClaim "other-registers"
  let (left, right) ← IO.ofExcept (loops loads)
  let st ← IO.ofExcept (Statement.find loads left right)
  return [
    from' "the counter starts at 1" (mayFail "start") c
      { given with facts := .linear false 6#5 { constant := 1#32, perRound := 1#32 } :: given.facts.drop 1 },
    from' "the counter goes up by 2" (mayFail "round") c
      { given with facts := .linear false 6#5 { perRound := 2#32 } :: given.facts.drop 1 },
    from' "the sums have nothing to do with each other" (mayFail "finish") c { given with facts := given.facts.take 2 },
    -- `t1` holds the number of rounds, and nothing is said about it on the right
    from' "the claim compares t1" (mayFail "finish") { c with mayDiffer := c.mayDiffer.filter (· ≠ 6#5) } given,
    -- `mv a0, t1`
    from' "the left returns its counter" (mayFail "finish") { c with left := c.left.set 6 (.word 0x00030513#32) } given,
    -- `bltu a1, a6`: without rounds left `a6` and `a1` are one row, so this branch never leaves
    from' "the right goes round once more" "the finish has no clauses: a side does not get there"
      { c with right := c.right.set 2 (.word 0x0105e863#32) } given,
    -- `bltu t1, a1`
    from' "the left leaves while rounds are left" (mayFail "round")
      { c with left := c.left.set 2 (.word 0x00b36863#32) } given,
    ("a load outside the memory of the claim", mayFail "round",
      judged (dir / "outside") { loads with memory := loads.memory.map fun part => { part with size := 4 } } st
        left.head right.head)]

def suite : Suite where
  name := "rounds from the solver"
  run _ := IO.FS.withTempDir fun dir => do
    -- side by side, as the groups run
    let tasks ← (proofs dir).mapM fun (name, says) => return (name, ← IO.asTask says .dedicated)
    let accepted ← tasks.mapM fun (name, t) => do
      let got ← IO.ofExcept (← IO.wait t)
      return check s!"{name}: {got}" (got.startsWith "accepted: [Lean default, ")
    let refused ← (← refused dir).mapM fun (name, why, says) => do
      let got ← says
      return check s!"{name}: {got}" (got == s!"no proof: {why}")
    return .all (accepted ++ refused)

end Tests.Rounds
