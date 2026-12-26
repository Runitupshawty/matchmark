/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Workshop
import Tests.Suite

/-! Checks the throwaway project: time limits, a clean environment, building and exporting. -/

namespace Tests.Project

open Matchmark Matchmark.Prove

/-- `add a0, a0, a1; ret` against `add a0, a1, a0; ret` -/
def swapped : Claim where
  left := [0x00b50533#32, 0x00008067#32]
  right := [0x00a58533#32, 0x00008067#32]
  assume := []
  mayDiffer := []

/-- A handwritten proof that both do the same. -/
def swappedProof : Draft where
  verdict := .equivalent
  proof :=
"  refine ⟨⟨fun _ => 0#32, by intro c hc; cases hc⟩, fun r _ => ?_⟩
  have h1 : decode 0x00b50533#32 = some (.reg .add 10#5 10#5 11#5) := by decide +kernel
  have h2 : decode 0x00a58533#32 = some (.reg .add 10#5 11#5 10#5) := by decide +kernel
  have h3 : decode 0x00008067#32 = some .ret := by decide +kernel
  have same : exec r (.reg .add 10#5 10#5 11#5) = exec r (.reg .add 10#5 11#5 10#5) := by
    simp only [exec, Op.eval]; rw [BitVec.add_comm]
  refine ⟨_, _, by simp [claim, run, h1, h3]; rfl, by simp [claim, run, h2, h3]; rfl, ?_⟩
  rw [same]
  exact ⟨rfl, fun _ _ => rfl⟩"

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
