/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Calls
import Matchmark.Prove.CallCheck
import Matchmark.Prove.Memory
import Matchmark.Prove.Loops
import Matchmark.Prove.ArmRun
import Matchmark.Prove.ArmImage
import Matchmark.Prove.Sat.Arm
import Matchmark.Prove.Sat.ArmCheck
import Matchmark.Prove.Sat.Check
import Matchmark.Prove.Sat.Bytes
import Matchmark.Prove.Sat.CallProblem
import Matchmark.Prove.Sat.Choice
import Matchmark.Prove.Sat.Index
import Matchmark.Prove.Sat.Memory
import Matchmark.Prove.Sat.Paths
import Matchmark.Prove.Sat.Place
import Matchmark.Prove.Sat.Step
import Matchmark.Prove.Sat.Total
import Matchmark.Prove.Sat.Round
import Matchmark.Prove.Sat.Stores
import Matchmark.Prove.Sat.Values
import Matchmark.Trusted.Project

/-!
# The lemmas that proofs use, compiled

A proof that the search writes imports lemmas from `Matchmark/Prove/`. Compiling those takes longer
than checking most proofs. So they are compiled once for each version of Matchmark and kept in the
user's cache folder.

The judge never looks there. It gets the proof as plain data, lemmas included, and compiles the
statement by itself.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Library

open System (FilePath)

/-- The lemmas, with the modules that they rest on: path and content. -/
def files : List (String × String) := Project.files ++ [
  ("Matchmark/Prove/Memory.lean", include_str "Memory.lean"),
  ("Matchmark/Prove/Calls.lean", include_str "Calls.lean"),
  ("Matchmark/Prove/CallCheck.lean", include_str "CallCheck.lean"),
  ("Matchmark/Prove/Loops.lean", include_str "Loops.lean"),
  ("Matchmark/Prove/Joined.lean", include_str "Joined.lean"),
  ("Matchmark/Prove/ArmRun.lean", include_str "ArmRun.lean"),
  ("Matchmark/Prove/Run.lean", include_str "Run.lean"),
  ("Matchmark/Prove/Sat/Resolution.lean", include_str "Sat/Resolution.lean"),
  ("Matchmark/Prove/Sat/Rows.lean", include_str "Sat/Rows.lean"),
  ("Matchmark/Prove/Sat/Choice.lean", include_str "Sat/Choice.lean"),
  ("Matchmark/Prove/Sat/Bitwise.lean", include_str "Sat/Bitwise.lean"),
  ("Matchmark/Prove/Sat/Sum.lean", include_str "Sat/Sum.lean"),
  ("Matchmark/Prove/Sat/Shift.lean", include_str "Sat/Shift.lean"),
  ("Matchmark/Prove/Sat/Compare.lean", include_str "Sat/Compare.lean"),
  ("Matchmark/Prove/Sat/Operations.lean", include_str "Sat/Operations.lean"),
  ("Matchmark/Prove/Sat/Index.lean", include_str "Sat/Index.lean"),
  ("Matchmark/Prove/Sat/Memory.lean", include_str "Sat/Memory.lean"),
  ("Matchmark/Prove/Sat/Total.lean", include_str "Sat/Total.lean"),
  ("Matchmark/Prove/Sat/Mix.lean", include_str "Sat/Mix.lean"),
  ("Matchmark/Prove/Sat/Span.lean", include_str "Sat/Span.lean"),
  ("Matchmark/Prove/Sat/Step.lean", include_str "Sat/Step.lean"),
  ("Matchmark/Prove/Sat/Place.lean", include_str "Sat/Place.lean"),
  ("Matchmark/Prove/Sat/Bytes.lean", include_str "Sat/Bytes.lean"),
  ("Matchmark/Prove/Sat/Access.lean", include_str "Sat/Access.lean"),
  ("Matchmark/Prove/Sat/Linear.lean", include_str "Sat/Linear.lean"),
  ("Matchmark/Prove/Sat/Lookup.lean", include_str "Sat/Lookup.lean"),
  ("Matchmark/Prove/Sat/Paths.lean", include_str "Sat/Paths.lean"),
  ("Matchmark/Prove/Sat/Check.lean", include_str "Sat/Check.lean"),
  ("Matchmark/Prove/Sat/Half.lean", include_str "Sat/Half.lean"),
  ("Matchmark/Prove/Sat/Keys.lean", include_str "Sat/Keys.lean"),
  ("Matchmark/Prove/Sat/CallRun.lean", include_str "Sat/CallRun.lean"),
  ("Matchmark/Prove/Sat/CallDemand.lean", include_str "Sat/CallDemand.lean"),
  ("Matchmark/Prove/Sat/CallMemory.lean", include_str "Sat/CallMemory.lean"),
  ("Matchmark/Prove/Sat/CallEvent.lean", include_str "Sat/CallEvent.lean"),
  ("Matchmark/Prove/Sat/CallWays.lean", include_str "Sat/CallWays.lean"),
  ("Matchmark/Prove/Sat/CallWalk.lean", include_str "Sat/CallWalk.lean"),
  ("Matchmark/Prove/Sat/CallProblem.lean", include_str "Sat/CallProblem.lean"),
  ("Matchmark/Prove/Sat/Arm.lean", include_str "Sat/Arm.lean"),
  ("Matchmark/Prove/ArmImage.lean", include_str "ArmImage.lean"),
  ("Matchmark/Prove/Sat/ArmCheck.lean", include_str "Sat/ArmCheck.lean"),
  ("Matchmark/Prove/Sat/Load.lean", include_str "Sat/Load.lean"),
  ("Matchmark/Prove/Statement.lean", include_str "Statement.lean"),
  ("Matchmark/Prove/Sat/Values.lean", include_str "Sat/Values.lean"),
  ("Matchmark/Prove/Sat/Stores.lean", include_str "Sat/Stores.lean"),
  ("Matchmark/Prove/Sat/Round.lean", include_str "Sat/Round.lean")]

/-- Where Lake puts the compiled modules of a project. -/
private def modules (dir : FilePath) : FilePath := dir / ".lake" / "build" / "lib" / "lean"

/-- Compiles modules in `dir` and says which folder has the results. -/
def compile (dir : FilePath) (files : List (String × String)) : IO FilePath := do
  files.forM fun (path, content) => Project.writeFile dir path content
  let some built ← Project.run dir "lake" #["build", "Matchmark"] 600
    | throw <| IO.userError "compiling Matchmark's lemmas took more than ten minutes"
  if built.code != 0 then
    throw <| IO.userError s!"Matchmark's lemmas do not compile:\n{built.out}{built.err}"
  return modules dir

/-- The user's cache folder, chosen from environment settings. -/
def cacheFolder (windows : Bool) (setting : String → Option String) : Option FilePath :=
  let folder (name : String) := ((setting name).filter (· ≠ "")).map FilePath.mk
  folder "XDG_CACHE_HOME" <|>
    if windows then folder "LOCALAPPDATA" else (folder "HOME").map (· / ".cache")

/-- The user's folder for things that a program can make again, if there is one. -/
def cache : IO (Option FilePath) := do
  let xdg ← IO.getEnv "XDG_CACHE_HOME"
  let localApp ← IO.getEnv "LOCALAPPDATA"
  let home ← IO.getEnv "HOME"
  return cacheFolder System.Platform.isWindows fun name =>
    if name == "XDG_CACHE_HOME" then xdg else if name == "LOCALAPPDATA" then localApp else home

/--
The compiled lemmas. The first run of a version compiles them, and others that come meanwhile wait
for it. If the cache folder cannot be used, they are compiled in `dir` for this run alone.
-/
def compiled (dir : FilePath) : IO FilePath := do
  let some cache ← cache | compile dir files
  let kept := cache / "matchmark" / toString (hash files)
  let locked ← try
      IO.FS.createDirAll kept
      let lock ← IO.FS.Handle.mk (kept / "lock") .write
      lock.lock
      pure (some lock)
    catch _ => pure none
  let some lock := locked | compile dir files
  try
    let ready := modules kept / "ready"
    unless ← ready.pathExists do
      discard <| compile kept files
      IO.FS.writeFile ready ""
    return modules kept
  finally lock.unlock

end Matchmark.Prove.Library
