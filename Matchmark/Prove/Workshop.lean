/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Project

/-!
# Trying out proofs

A workshop is a throwaway project in which the search writes a proof as Lean source, builds it and
exports it. An exported proof is plain data: every definition and proof term it rests on, one per
line. That file is what the judge gets to see.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open System (FilePath)

/-- A folder set up for proofs about one claim. -/
structure Workshop where
  dir : FilePath
  claim : Claim
  /-- the program that exports a proof -/
  exporter : String

/-- A proof written as Lean source. -/
structure Draft where
  verdict : Verdict
  /-- modules to import, for example `Std.Tactic.BVDecide` -/
  imports : List String := []
  /-- Lean source that goes before the theorem -/
  lemmas : String := ""
  /-- the tactics that prove the theorem, indented by two spaces -/
  proof : String

/-- The whole source file for a draft. -/
def Draft.source (d : Draft) (c : Claim) : String :=
  String.join (d.imports.map fun m => s!"import {m}\n") ++
  Challenge.header c ++ d.lemmas ++ "\n" ++ Challenge.statement d.verdict ++ d.proof ++ "\n"

/--
What Lean's judge wants to find in an exported proof besides the theorem: the axioms, and the
definitions that the checkers treat specially.
-/
def alwaysExported : Array String := #[
  "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "propext", "Quot.sound", "Classical.choice",
  "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
  "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
  "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
  "optParam", "autoParam", "semiOutParam", "outParam"]

/--
Sets up the folder. `library` holds the modules that drafts may import from Matchmark: path and
content, for example `("Matchmark/Prove/Lemmas.lean", include_str "Lemmas.lean")`.
-/
def Workshop.setUp (dir : FilePath) (claim : Claim) (library : List (String × String)) :
    IO Workshop := do
  Project.write dir
  library.forM fun (path, content) => Project.writeFile dir path content
  let some prefix? ← Project.run dir "lean" #["--print-prefix"] 60
    | throw <| IO.userError "lean did not answer within a minute"
  if prefix?.code != 0 then
    throw <| IO.userError s!"lean does not run here: {prefix?.err.trimAscii}"
  let exporter := FilePath.mk prefix?.out.trimAscii.toString / "bin" / "leanexport"
  return { dir, claim, exporter := exporter.toString }

/-- Builds a draft and exports it. The error says why that did not work. -/
def Workshop.try (w : Workshop) (d : Draft) (seconds : Nat) : IO (Except String FilePath) := do
  Project.writeFile w.dir "Solution.lean" (d.source w.claim)
  let some built ← Project.run w.dir "lake" #["build", "Solution"] seconds
    | return .error s!"the proof was not finished after {seconds} seconds"
  if built.code != 0 then
    return .error (built.out ++ built.err)
  let some exported ← Project.run w.dir "lake"
      (#["env", w.exporter, "Solution", "--", "verdict"] ++ alwaysExported) 60
    | return .error "exporting the proof took more than a minute"
  if exported.code != 0 then
    return .error s!"the proof could not be exported: {exported.err}"
  let file := w.dir / "proof.export"
  IO.FS.writeFile file exported.out
  return .ok file

end Matchmark.Prove
