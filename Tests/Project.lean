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

/-- Names the Lean version in a folder outside the repository. Without it `lean` runs there only if elan has a
default, or if `lake test` has put the version's own folder into `PATH`. -/
def nameLean (dir : System.FilePath) : IO Unit := do
  IO.FS.writeFile (dir / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")

def cleanEnvironment : IO Result :=
  IO.FS.withTempDir fun dir => do
    nameLean dir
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

-- Every setting of `Project.unset`, written out again: a list taken from there could not miss one.
def cleared : List String := [
  "ELAN_TOOLCHAIN", "LAKE", "LAKE_HOME", "LAKE_CONFIG", "LAKE_OVERRIDE_LEAN", "LAKE_PKG_URL_MAP",
  "LEAN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_AR", "LEAN_CC", "LEAN_OPTS"]

-- A probe gets all the settings and some input, and starts a program that says what of both reached it.
def nothingHandedOn : IO Result :=
  IO.FS.withTempDir fun dir => do
    let python := if System.Platform.isWindows then "python" else "python3"
    IO.FS.writeFile (dir / "report.py")
      "import os, sys\nprint([n for n in sys.argv[1:] if n in os.environ], repr(sys.stdin.read()))\n"
    IO.FS.writeFile (dir / "probe.lean") <|
      "import Matchmark.Trusted.Project\n\ndef main (args : List String) : IO Unit := do\n" ++
      "  let present ← args.tail.filterM fun name => return (← IO.getEnv name).isSome\n" ++
      "  let some answer ← Matchmark.Project.run (System.FilePath.mk args.head!) \"" ++ python ++
      "\" (#[\"report.py\"] ++ args.tail.toArray) 60 | return\n" ++
      "  IO.println s!\"{present.length} {answer.out.trimAscii}\"\n"
    let prefix? ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
    let root := prefix?.stdout.trimAscii.toString
    let settings := cleared.toArray.map fun name => (name, some <|
      if name == "LEAN_SYSROOT" then root else if name == "LEAN_PATH" then ".lake/build/lib/lean" else "wrong")
    -- the compiler itself, because elan's `lean` would obey `ELAN_TOOLCHAIN`
    let answer ← IO.Process.output {
      cmd := (System.FilePath.mk root / "bin" / "lean").toString
      args := #["--run", (dir / "probe.lean").toString, dir.toString] ++ cleared.toArray
      env := settings } (some "input of the caller")
    return check s!"no setting and no input reaches a command: {answer.stdout} {answer.stderr}"
      (answer.stdout.trimAscii == s!"{cleared.length} [] ''")

-- Run the probe in its own process, so changing SYSTEMROOT cannot affect other tests.
def stopFailure : IO Result := do
  if !System.Platform.isWindows then return check "Windows stop failure is not applicable" true
  IO.FS.withTempDir fun dir => do
    nameLean dir
    IO.FS.writeFile (dir / "sleeper.lean") "def main : IO Unit := IO.sleep 7000\n"
    IO.FS.writeFile (dir / "probe.lean")
      "import Matchmark.Trusted.Project\n\ndef main (args : List String) : IO Unit := do\n  let result ← (Matchmark.Project.run (System.FilePath.mk args.head!) \"lean\" #[\"--run\", \"sleeper.lean\"] 2).toBaseIO\n  match result with\n  | .error e => IO.println s!\"error: {e}\"\n  | .ok _ => IO.println \"no error\"\n"
    let answer ← IO.Process.output {
      cmd := "lean"
      args := #["--run", (dir / "probe.lean").toString, dir.toString]
      env := #[compiled, ("SYSTEMROOT", some dir.toString)] }
    return check s!"a failed stop is an error: {answer.stdout} {answer.stderr}"
      (answer.exitCode == 0 && answer.stdout.contains "could not be stopped")

/-- Which file is taken for a program on Windows. The rule itself can be checked on every system. -/
def programLookup : IO Result :=
  IO.FS.withTempDir fun dir => do
    for (folder, name) in [("first", "one"), ("second", "one"), ("second", "two")] do
      Project.writeFile dir s!"{folder}/{name}.exe" ""
    let look (folders : List System.FilePath) (name : String) : IO (Option String) :=
      return (← (Project.windowsProgram (System.SearchPath.toString folders) name).toBaseIO).toOption
    let first := dir / "first"
    let second := dir / "second"
    -- The same folder, by a way that starts in the current one. On Windows it can be on another drive.
    let up := String.join ((← IO.currentDir).components.map fun _ => "../")
    let relative := System.FilePath.mk (up ++ (second.toString.drop 1).toString)
    let there := System.Platform.isWindows || (← (relative / "two.exe").pathExists)
    return .all [
      check "the first folder of PATH counts" ((← look [first, second] "one") == some (first / "one.exe").toString),
      check "later folders of PATH count too" ((← look [first, second] "two") == some (second / "two.exe").toString),
      check "a folder that depends on the current one does not count" (there && (← look [relative] "two") == none),
      check "a missing program is an error" ((← look [first] "two") == none)]

-- Somebody may start Matchmark in a folder that a stranger has filled. The probe does that with a program
-- that lies there under the name of one of Windows' own.
def plantedProgram : IO Result := do
  if !System.Platform.isWindows then return check "only Windows looks in the current folder first" true
  let some root ← IO.getEnv "SYSTEMROOT" | throw <| IO.userError "SYSTEMROOT is not set"
  IO.FS.withTempDir fun dir => do
    let planted := dir / "hostname.exe"
    IO.FS.writeBinFile planted (← IO.FS.readBinFile (System.FilePath.mk root / "System32" / "whoami.exe"))
    IO.FS.createDirAll (dir / "work")
    nameLean dir
    IO.FS.writeFile (dir / "probe.lean")
      "import Matchmark.Trusted.Project\n\ndef main : IO Unit := do\n  if let some answer ← Matchmark.Project.run \"work\" \"hostname\" #[] 60 then IO.print answer.out\n"
    let wrong ← IO.Process.output { cmd := planted.toString }
    let answer ← IO.Process.output {
      cmd := "lean"
      args := #["--run", "probe.lean"]
      cwd := some dir
      env := #[("LEAN_PATH", some (← IO.FS.realPath ".lake/build/lib/lean").toString)] }
    return check s!"a program in the current folder is not started: {answer.stdout} {answer.stderr}, not {wrong.stdout}"
      (answer.exitCode == 0 && answer.stdout.trimAscii != "" && answer.stdout.trimAscii != wrong.stdout.trimAscii)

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
  run _ := return .all [← timeLimit, ← cleanEnvironment, ← nothingHandedOn, ← stopFailure, ← programLookup, ← plantedProgram,
    ← cacheSettings, ← buildAndExport]

end Tests.Project
