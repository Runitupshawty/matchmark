/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Challenge

/-!
# The throwaway project a proof is built and judged in

Lean's tools work on a project folder. This file writes such a folder from text that is built into
the program, so a verdict never depends on files that happen to lie around. It also runs commands
in that folder with a time limit and without the settings of whoever started Matchmark.
-/

set_option autoImplicit false

namespace Matchmark.Project

open System (FilePath)

/-- The axioms a proof may use: Lean's three standard ones. -/
def axioms : List String := ["propext", "Quot.sound", "Classical.choice"]

/-- Everything in the folder except the statement and the proof: path and content. -/
def files : List (String × String) := [
  ("lean-toolchain", include_str "../../lean-toolchain"),
  ("lakefile.toml",
    "name = \"judged\"\n\n" ++
    "[[lean_lib]]\nname = \"Matchmark\"\nglobs = [\"Matchmark.+\"]\n\n" ++
    "[[lean_lib]]\nname = \"Challenge\"\n\n" ++
    "[[lean_lib]]\nname = \"Solution\"\n"),
  ("lake-manifest.json",
    "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [],\n" ++
    " \"name\": \"judged\", \"lakeDir\": \".lake\", \"fixedToolchain\": false}\n"),
  ("Matchmark/Trusted/RV32.lean", include_str "RV32.lean"),
  ("Matchmark/Trusted/Claim.lean", include_str "Claim.lean"),
  ("Matchmark/Trusted/Calls.lean", include_str "Calls.lean"),
  ("Matchmark/Trusted/Armv6M.lean", include_str "Armv6M.lean"),
  ("Matchmark/Trusted/ArmClaim.lean", include_str "ArmClaim.lean")]

/-- Writes one file, making the folders it needs. -/
def writeFile (dir : FilePath) (path content : String) : IO Unit := do
  let file := dir / path
  if let some parent := file.parent then IO.FS.createDirAll parent
  IO.FS.writeFile file content

/-- Writes the project into `dir`. -/
def write (dir : FilePath) : IO Unit :=
  files.forM fun (path, content) => writeFile dir path content

/-- What a command did. -/
structure Output where
  code : UInt32
  out : String
  err : String

/--
Settings that make Lean's tools look outside the folder or use another version. They are set when
Matchmark itself is started through `lake`.
-/
def unset : Array String := #[
  "ELAN_TOOLCHAIN", "LAKE", "LAKE_HOME", "LAKE_CONFIG", "LAKE_OVERRIDE_LEAN", "LAKE_PKG_URL_MAP",
  "LEAN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_AR", "LEAN_CC", "LEAN_OPTS"]

/--
Where a program is on Windows, by the setting `PATH`. Windows itself would look in the current folder first,
and anybody may have put a file there.
-/
def windowsProgram (path name : String) : IO String := do
  for folder in System.SearchPath.parse path do
    let file := folder / s!"{name}.exe"
    if folder.isAbsolute && (← file.pathExists) then return file.toString
  throw <| IO.userError s!"there is no {name}.exe in the folders of PATH"

/-- Runs a command in `dir`, adding `env` after clearing Lean settings. `none` means it timed out. -/
def run (dir : FilePath) (cmd : String) (args : Array String) (seconds : Nat)
    (env : Array (String × Option String) := #[]) : IO (Option Output) := do
  let cmd ← if System.Platform.isWindows && (FilePath.mk cmd).parent.isNone then
    windowsProgram ((← IO.getEnv "PATH").getD "") cmd else pure cmd
  let child ← IO.Process.spawn {
    cmd, args, cwd := some dir, env := unset.map (·, none) ++ env, setsid := true
    stdin := .null, stdout := .piped, stderr := .piped }
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let deadline := (← IO.monoMsNow) + seconds * 1000
  let mut ended := none
  while ended.isNone && (← IO.monoMsNow) < deadline do
    ended ← child.tryWait
    if ended.isNone then IO.sleep 20
  match ended with
  | some code =>
    return some { code, out := ← IO.ofExcept out.get, err := ← IO.ofExcept err.get }
  | none =>
    if System.Platform.isWindows then
      let stopped ← try
        let some root ← IO.getEnv "SYSTEMROOT" | throw <| IO.userError "SYSTEMROOT is not set"
        let taskkill := (FilePath.mk root / "System32" / "taskkill.exe").toString
        let result ← IO.Process.output { cmd := taskkill, args := #["/T", "/F", "/PID", toString child.pid] }
        pure (result.exitCode == 0)
      catch _ => pure false
      if !stopped && (← child.tryWait).isNone then
        throw <| IO.userError s!"{cmd} could not be stopped"
    else
      child.kill
    discard child.wait
    return none

end Matchmark.Project
