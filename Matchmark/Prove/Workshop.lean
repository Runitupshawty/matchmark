/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Library

/-!
# Trying out proofs

A workshop is a throwaway folder in which the search writes a proof as Lean source, compiles it and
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
  armClaim : Option Armv6M.Claim := none
  callsClaim : Option Calls.Claim := none
  /-- the folder with Lean's programs -/
  programs : FilePath
  /-- the folder with the compiled modules that drafts can import -/
  modules : FilePath

/-- A proof written as Lean source. -/
structure Draft where
  verdict : Verdict
  /-- modules to import, for example `Matchmark.Prove.Run` -/
  imports : List String := []
  /-- Lean source that goes before the theorem -/
  lemmas : String := ""
  /-- the tactics that prove the theorem, indented by two spaces -/
  proof : String
  /-- modules that are compiled here first, so that the draft can import them: path and content -/
  modules : List (String × String) := []

/-- The registers for an input, as Lean source. -/
def Input.regsSource (input : Input) : String :=
  "fun i => " ++ String.join (input.registers.map fun (reg, value) =>
    s!"if i = {Challenge.reg reg} then {Challenge.word value} else ") ++ "0#32"

/--
The byte at address `a` among these, which are in the order of their addresses, as Lean source. It halves the bytes
with each comparison, so that a table of many bytes stays a shallow term.
-/
def bytesSource (bytes : Array (BitVec 32 × BitVec 8)) : String :=
  if h : bytes.size = 0 then "0#8"
  else if bytes.size = 1 then
    let (address, byte) := bytes[0]
    s!"if a = {Challenge.word address} then 0x{byte.toHex}#8 else 0#8"
  else
    let middle := bytes.size / 2
    let (address, _) := bytes[middle]!
    s!"if a < {Challenge.word address} then {bytesSource (bytes.extract 0 middle)} " ++
      s!"else {bytesSource (bytes.extract middle bytes.size)}"
termination_by bytes.size
decreasing_by all_goals simp only [Array.size_extract]; omega

/-- Registers and memory for an input, as Lean source. -/
def Input.source (input : Input) : String :=
  s!"⟨{input.regsSource}, fun a => {bytesSource (sortedBytes input.bytes).toArray}⟩"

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

/-- Sets up the folder. Drafts can import Matchmark's lemmas, or else what is in `modules`. -/
def Workshop.setUp (dir : FilePath) (claim : Claim) (modules : Option FilePath := none) :
    IO Workshop := do
  Project.write dir
  let some prefix? ← Project.run dir "lean" #["--print-prefix"] 60
    | throw <| IO.userError "lean did not answer within a minute"
  if prefix?.code != 0 then
    throw <| IO.userError s!"lean does not run here: {prefix?.err.trimAscii}"
  let programs := FilePath.mk prefix?.out.trimAscii.toString / "bin"
  return { dir, claim, programs, modules := ← modules.getDM (Library.compiled dir) }

/-- Sets up a workshop for an Arm claim. -/
def Workshop.setUpArm (dir : FilePath) (claim : Armv6M.Claim) (modules : Option FilePath := none) :
    IO Workshop := do
  let w ← Workshop.setUp dir { left := [], right := [], assume := [], mayDiffer := [] } modules
  return { w with armClaim := some claim }

/-- Sets up a workshop for a claim with calls. -/
def Workshop.setUpCalls (dir : FilePath) (claim : Calls.Claim) (modules : Option FilePath := none) :
    IO Workshop := do
  let w ← Workshop.setUp dir { left := [], right := [], assume := [], mayDiffer := [] } modules
  return { w with callsClaim := some claim }

/-- The start of the statement file, which defines the claim. -/
def Workshop.header (w : Workshop) : String :=
  match w.armClaim, w.callsClaim with
  | some c, _ => Challenge.armHeader c
  | none, some c => Challenge.callsHeader c
  | none, none => Challenge.header w.claim

/-- Compiles a draft and exports it. The error says why that did not work. -/
def Workshop.try (w : Workshop) (d : Draft) (seconds : Nat) : IO (Except String FilePath) := do
  let source := String.join (d.imports.map fun m => s!"import {m}\n") ++
    w.header ++ d.lemmas ++ "\n" ++ Challenge.statement d.verdict ++ d.proof ++ "\n"
  Project.writeFile w.dir "Solution.lean" source
  let run (program : String) (args : Array String) (seconds : Nat) :=
    Project.run w.dir (w.programs / program).toString args seconds
      #[("LEAN_PATH", some s!"{w.modules}{System.SearchPath.separator}.")]
  for (path, content) in d.modules do
    Project.writeFile w.dir path content
    let some built ← run "lean" #["-o", (FilePath.mk path).withExtension "olean" |>.toString, path] seconds
      | return .error s!"{path} was not compiled after {seconds} seconds"
    if built.code != 0 then
      return .error (built.out ++ built.err)
  let some built ← run "lean" #["-o", "Solution.olean", "Solution.lean"] seconds
    | return .error s!"the proof was not finished after {seconds} seconds"
  if built.code != 0 then
    return .error (built.out ++ built.err)
  let some exported ← run "leanexport" (#["Solution", "--", "verdict"] ++ alwaysExported) 60
    | return .error "exporting the proof took more than a minute"
  if exported.code != 0 then
    return .error s!"the proof could not be exported: {exported.err}"
  let file := w.dir / "proof.export"
  IO.FS.writeFile file exported.out
  return .ok file

/--
Tries a proof that reads a SAT solver's steps from the file `steps.txt`. The solver has found an answer then, so
the error says that it was Lean that did not get to the end.
-/
def Workshop.trySteps (w : Workshop) (steps : String) (d : Draft) (seconds : Nat) :
    IO (Except String FilePath) := do
  IO.FS.writeFile (w.dir / "steps.txt") steps
  return (← w.try d seconds).mapError fun reason =>
    -- behind the first line, Lean shows the whole proof
    "A SAT solver found that no input can differ, but Lean did not get through its steps: " ++
      (reason.takeWhile (· ≠ '\n')).toString

end Matchmark.Prove
