/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Samples

/-! Checks the throwaway project: time limits, a clean environment, building and exporting. -/

namespace Tests.Project

open Matchmark Matchmark.Prove Samples

def timeLimit : IO Result :=
  IO.FS.withTempDir fun dir => do
    let start ← IO.monoMsNow
    let stopped := (← Project.run dir "sleep" #["30"] 1).isNone
    let quick := (← IO.monoMsNow) - start < 5000
    return check "a command that runs too long is stopped" (stopped && quick)

def cleanEnvironment : IO Result :=
  IO.FS.withTempDir fun dir => do
    let some answer ← Project.run dir "printenv" #["LEAN_PATH"] 10
      | return check "printenv answers" false
    return check "LEAN_PATH does not reach the commands" (answer.code != 0)

def buildAndExport : IO Result :=
  IO.FS.withTempDir fun dir => do
    let w ← Workshop.setUp dir swapped []
    let good ← w.try swappedProof 120
    let bad ← w.try { swappedProof with proof := "  exact trivial" } 120
    return .all [
      match good with
      | .ok _ => check "a right proof is exported" true
      | .error e => check s!"a right proof is exported: {e}" false,
      check "a wrong proof is an error" (bad matches .error _)]

def suite : Suite where
  name := "project folder"
  run := return .all [← timeLimit, ← cleanEnvironment, ← buildAndExport]

end Tests.Project
