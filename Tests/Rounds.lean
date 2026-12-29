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

def suite : Suite where
  name := "rounds from the solver"
  run _ := IO.FS.withTempDir fun dir => do
    let accepted := "accepted: [Lean default, "
    let c ← Tests.InStep.pairClaim "registers-only"
    let given ← judged (dir / "given") c registersOnly 2 2
    return .all [
      check s!"registers only, the statement given: {given}" (given.startsWith accepted)]

end Tests.Rounds
