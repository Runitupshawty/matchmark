/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Samples

/-! Checks the throwaway project: time limits, a clean environment, building and exporting. -/

namespace Tests.Project

open Matchmark Matchmark.Prove Samples

-- Each process starts the next, then writes a file only if it survives the time limit.
def treeProgram : String :=
"import Lean

def main (args : List String) : IO Unit := do
  let depth := args.head!.toNat!
  if depth < 2 then
    discard <| IO.Process.spawn { cmd := \"lean\", args := #[\"--run\", \"tree.lean\", toString (depth + 1)] }
  IO.FS.writeFile (toString depth ++ \".ready\") (toString (← IO.Process.getPID))
  IO.sleep 20000
  IO.FS.writeFile (toString depth ++ \".survived\") \"alive\"
"

def processRuns (pid : String) : IO Bool := do
  if System.Platform.isWindows then
    let some root ← IO.getEnv "SYSTEMROOT" | throw <| IO.userError "SYSTEMROOT is not set"
    let tasklist := (System.FilePath.mk root / "System32" / "tasklist.exe").toString
    let result ← IO.Process.output { cmd := tasklist, args := #["/FI", s!"PID eq {pid}", "/FO", "CSV", "/NH"] }
    if result.exitCode != 0 then throw <| IO.userError "tasklist failed"
    return result.stdout.contains s!"\"{pid}\""
  else
    let result ← IO.Process.output { cmd := "/bin/kill", args := #["-0", pid] }
    return result.exitCode == 0

def timeLimit : IO Result :=
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "tree.lean") treeProgram
    let stopped := (← Project.run dir "lean" #["--run", "tree.lean", "0"] 10).isNone
    let started ← (List.range 3).mapM fun n => (dir / s!"{n}.ready").pathExists
    let running ← (List.range 3).mapM fun n => do
      if started[n]! then processRuns (← IO.FS.readFile (dir / s!"{n}.ready")) else pure true
    IO.sleep 22000
    let survived ← (List.range 3).mapM fun n => (dir / s!"{n}.survived").pathExists
    return .all [check "the process tree started" (started.all id),
      check "the process tree was stopped" (stopped && running.all (!·) && survived.all (!·))]

def cleanEnvironment : IO Result :=
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "env.lean")
      "def main : IO Unit := do\n  IO.println ((← IO.getEnv \"LEAN_PATH\").getD \"absent\")\n"
    let some answer ← Project.run dir "lean" #["--run", "env.lean"] 10
      | return check "the environment probe answers" false
    let some added ← Project.run dir "lean" #["--run", "env.lean"] 10 #[("LEAN_PATH", some "test")]
      | return check "the environment probe answers with an added setting" false
    return .all [check "LEAN_PATH does not reach the commands" (answer.out.trimAscii == "absent"),
      check "settings can be passed to commands" (added.out.trimAscii == "test")]

def buildAndExport : IO Result :=
  IO.FS.withTempDir fun dir => do
    let w ← Workshop.setUp dir swapped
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
