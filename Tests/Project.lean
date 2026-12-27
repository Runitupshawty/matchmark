/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Samples

/-! Checks the throwaway project: time limits, a clean environment, building and exporting, and what went wrong. -/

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

/-- An error in one line, which names the SAT solver and gives this reason. -/
def says (label : String) (outcome : Except String System.FilePath) (reason : String) : Result :=
  match outcome with
  | .ok _ => check s!"{label}: it is accepted" false
  | .error e => check s!"{label}: {e}" <| !e.contains '\n' &&
      e.startsWith s!"A SAT solver found that no input can differ, but Lean did not get through its steps: {reason}"

def buildAndExport : IO Result :=
  IO.FS.withTempDir fun dir => do
    let w ← Workshop.setUp dir swapped
    let good ← w.try swappedProof 120
    let wrong := { swappedProof with proof := "  exact trivial" }
    let bad ← w.try wrong 120
    let refused ← w.trySteps "" wrong 120
    let late ← w.trySteps "" swappedProof 0
    return .all [
      match good with
      | .ok _ => check "a right proof is exported" true
      | .error e => check s!"a right proof is exported: {e}" false,
      check "a wrong proof is an error" (bad matches .error _),
      says "Lean refuses a SAT solver's steps" refused "Solution.lean:",
      says "Lean has no time for a SAT solver's steps" late "the proof was not finished after 0 seconds"]

def suite : Suite where
  name := "project folder"
  run := return .all [← timeLimit, ← cleanEnvironment, ← buildAndExport]

end Tests.Project
