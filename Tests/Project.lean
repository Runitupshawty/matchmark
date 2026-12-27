/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Samples

/-! Checks the throwaway project: time limits, a clean environment, building and exporting, and what went wrong. -/

namespace Tests.Project

open Matchmark Matchmark.Prove Samples

-- Each process starts the next and waits to be stopped.
def treeProgram : String :=
"import os, subprocess, sys, time
from pathlib import Path
depth = int(sys.argv[1])
if depth < 2:
    subprocess.Popen([sys.executable, __file__, str(depth + 1)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
Path(str(depth) + '.ready').write_text(str(os.getpid()))
time.sleep(120)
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
    IO.FS.writeFile (dir / "tree.py") treeProgram
    let python := if System.Platform.isWindows then "python" else "python3"
    let seconds := if System.Platform.isWindows then 30 else 10
    let stopped := (← Project.run dir python #["tree.py", "0"] seconds).isNone
    let started ← (List.range 3).mapM fun n => (dir / s!"{n}.ready").pathExists
    let pids ← (List.range 3).mapM fun n => do
      if started[n]! then IO.FS.readFile (dir / s!"{n}.ready") else pure ""
    let deadline := (← IO.monoMsNow) + 5000
    let mut running := true
    while running && (← IO.monoMsNow) < deadline do
      let states ← pids.mapM fun pid => if pid == "" then pure true else processRuns pid
      running := states.any id
      if running then IO.sleep 100
    return .all [check "the process tree started" (started.all id),
      check "the process tree was stopped" (stopped && !running)]

def cleanEnvironment : IO Result :=
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "env.lean")
      "def main : IO Unit := do\n  IO.println ((← IO.getEnv \"LEAN_PATH\").getD \"absent\")\n"
    let some answer ← Project.run dir "lean" #["--run", "env.lean"] 60
      | return check "the environment probe answers" false
    let some added ← Project.run dir "lean" #["--run", "env.lean"] 60 #[("LEAN_PATH", some "test")]
      | return check "the environment probe answers with an added setting" false
    return .all [check "LEAN_PATH does not reach the commands" (answer.out.trimAscii == "absent"),
      check "settings can be passed to commands" (added.out.trimAscii == "test")]

-- For programs that import Matchmark: `lake test` sets this too, but the test program may be run without it.
def compiled : String × Option String := ("LEAN_PATH", some ".lake/build/lib/lean")

-- Run the probe in its own process, so changing SYSTEMROOT cannot affect other tests.
def stopFailure : IO Result := do
  if !System.Platform.isWindows then return check "Windows stop failure is not applicable" true
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "sleeper.lean") "def main : IO Unit := IO.sleep 7000\n"
    IO.FS.writeFile (dir / "probe.lean")
      "import Matchmark.Trusted.Project\n\ndef main (args : List String) : IO Unit := do\n  let result ← (Matchmark.Project.run (System.FilePath.mk args.head!) \"lean\" #[\"--run\", \"sleeper.lean\"] 2).toBaseIO\n  match result with\n  | .error e => IO.println s!\"error: {e}\"\n  | .ok _ => IO.println \"no error\"\n"
    let answer ← IO.Process.output {
      cmd := "lean"
      args := #["--run", (dir / "probe.lean").toString, dir.toString]
      env := #[compiled, ("SYSTEMROOT", some dir.toString)] }
    return check s!"a failed stop is an error: {answer.stdout} {answer.stderr}"
      (answer.exitCode == 0 && answer.stdout.contains "could not be stopped")

def cacheSettings : IO Result := do
  let choose (windows : Bool) (xdg localApp home : Option String) :=
    Library.cacheFolder windows fun name =>
      if name == "XDG_CACHE_HOME" then xdg else if name == "LOCALAPPDATA" then localApp else home
  let path := System.FilePath.mk
  let integration ← IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "cache.lean")
      "import Matchmark.Prove.Library\n\ndef main : IO Unit := do\n  match ← Matchmark.Prove.Library.cache with\n  | some path => IO.println path\n  | none => IO.println \"none\"\n"
    let answer ← IO.Process.output {
      cmd := "lean"
      args := #["--run", (dir / "cache.lean").toString]
      env := #[compiled, ("XDG_CACHE_HOME", some dir.toString)] }
    return check "cache reads XDG_CACHE_HOME" (answer.exitCode == 0 && answer.stdout.trimAscii.toString == dir.toString)
  return .all [integration,
    check "XDG takes precedence on Windows" (choose true (some "xdg") (some "local") (some "home") == some (path "xdg")),
    check "XDG takes precedence elsewhere" (choose false (some "xdg") (some "local") (some "home") == some (path "xdg")),
    check "Windows uses local app data" (choose true (some "") (some "local") (some "home") == some (path "local")),
    check "other systems use home" (choose false none (some "local") (some "home") == some (path "home" / ".cache")),
    check "empty settings are absent" (choose true (some "") (some "") (some "home") == none),
    check "missing settings are absent" (choose false none none (some "") == none)]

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
  run := return .all [← timeLimit, ← cleanEnvironment, ← stopFailure, ← cacheSettings, ← buildAndExport]

end Tests.Project
