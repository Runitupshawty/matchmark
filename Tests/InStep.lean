/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.InStep
import Matchmark.Trusted.Judge
import Tests.Judge
import Tests.Loops

/-!
The search for loops in step: the loop starts it finds, the connecting statement it takes from test runs, and the
proof it writes, which the judge has to accept.
-/

namespace Tests.InStep

open Matchmark Matchmark.RV32 Matchmark.Prove Matchmark.Prove.InStep
open System (FilePath)

/-- The statement that `Tests/Loops.lean` proves `inStep` with. -/
def handStatement : Statement where
  rounds := 11#5
  facts := [.linear false 13#5 { perRound := 1#32 }, .linear true 10#5 { terms := [(1#32, 10#5)], perRound := 4#32 },
    .linear true 14#5 { terms := [(1#32, 10#5), (4#32, 11#5)] }, .same 12#5 12#5]
  sameMemory := false
  leftWritten := [12#5, 13#5, 14#5, 15#5]
  rightWritten := [10#5, 12#5, 14#5, 15#5]

/-- What the judge says about a draft for a claim. -/
def judged (dir : FilePath) (c : Claim) (d : Draft) : IO String := do
  match ← (← Workshop.setUp dir c).try d 300 with
  | .error e => return s!"no proof: {e}"
  | .ok file => return Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge c .equivalent file)

def suite : Suite where
  name := "loops in step"
  run _ := IO.FS.withTempDir fun dir => do
    let accepted := "accepted: [Lean default, "
    let c := Tests.Loops.inStep
    let (left, right) ← IO.ofExcept (shapes c)
    let given ← judged (dir / "given") c (handStatement.draft c left right).draft
    let found ← IO.ofExcept (Statement.find c left right)
    if (← IO.getEnv "MATCHMARK_SHOW").isSome then
      IO.eprintln (repr found)
      let d := (found.draft c left right).draft
      IO.eprintln (d.lemmas ++ "\n" ++ d.proof)
    let searched ← judged (dir / "found") c (found.draft c left right).draft
    return .all [
      check s!"loop starts: {left.head}, {right.head}" (left.head == 2 && right.head == 3),
      check s!"the proof from the given statement: {given}" (given.startsWith accepted),
      check s!"the proof from the statement found: {searched}" (searched.startsWith accepted)]

end Tests.InStep
