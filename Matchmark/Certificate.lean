/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Trusted.ClaimFile
import Matchmark.Trusted.Project

/-!
# Certificates

A certificate is a folder with everything that is needed to check a verdict again, without any
search and without trust in whoever made it:

- `claim.json`: the claim, with all code written out
- `certificate.json`: the verdict, who checked it, what it takes for granted, what it does not say
- `proof.export`: the proof

All of it is data. Checking a certificate never runs anything from it.
-/

set_option autoImplicit false

namespace Matchmark

open Lean (Json toJson)
open System (FilePath)
open Prove (Input)

structure Certificate where
  claim : Claim
  verdict : Verdict
  /-- for the verdict `different`: an input that shows a difference -/
  input : Option Input
  /-- the program that made it -/
  madeBy : String

namespace Certificate

/-- The version, as `lakefile.toml` gives it. -/
def version : String :=
  (((include_str "../lakefile.toml").splitOn "\nversion = \"")[1]!.splitOn "\"")[0]!

/-- This program, as certificates name it. The proof depends on both versions. -/
def thisProgram : String :=
  s!"matchmark {version} with {(include_str "../lean-toolchain").trimAscii}"

def verdictName : Verdict → String
  | .equivalent => "equivalent"
  | .different => "different"

def inputJson (input : Input) : Json :=
  .mkObj <| input.map fun (reg, value) => (ClaimFile.regName reg, .str s!"0x{value.toHex}")

/-- What has to be true besides the proof for the verdict to hold on a real processor. -/
def takesForGranted : List String := [
  "The processor carries out these instructions as Matchmark/Trusted/RV32.lean says.",
  "The code is entered at its first instruction, and nothing else changes the registers meanwhile.",
  "Every input meets the conditions under 'assume' in claim.json.",
  "Whoever calls the code does not rely on the registers under 'mayDiffer' in claim.json."]

def doesNotSay : List String := [
  "How long the code takes.",
  "Whether the code in claim.json is the code in your program."]

/-- Makes sure that a certificate can go into this folder, which must be new or empty. -/
def checkFree (dir : FilePath) : IO Unit := do
  if ← dir.pathExists then
    unless (← dir.readDir).isEmpty do
      throw <| IO.userError s!"the folder {dir} for the certificate is not empty"

/-- The file with the proof. -/
def proof (dir : FilePath) : FilePath := dir / "proof.export"

def write (dir : FilePath) (c : Certificate) (checkers : List String) (exported : FilePath) :
    IO Unit := do
  checkFree dir
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (proof dir) (← IO.FS.readBinFile exported)
  IO.FS.writeFile (dir / "claim.json") (ClaimFile.render c.claim)
  let input := c.input.elim [] fun input => [("input", inputJson input)]
  IO.FS.writeFile (dir / "certificate.json") <| (·.pretty ++ "\n") <| Json.mkObj <| [
    ("format", toJson 1),
    ("verdict", toJson (verdictName c.verdict)),
    ("madeBy", toJson c.madeBy),
    ("proofCheckers", toJson checkers),
    ("axioms", toJson Project.axioms),
    ("takesForGranted", toJson takesForGranted),
    ("doesNotSay", toJson doesNotSay)] ++ input

/-- Reads a certificate. This only makes sure that there is a proof, and does not check it. -/
def read (dir : FilePath) : IO Certificate := do
  unless ← (proof dir).pathExists do throw <| IO.userError s!"there is no {proof dir}"
  let file := dir / "claim.json"
  let claim ← ClaimFile.load file
  -- a claim that names other files would not be the same claim everywhere
  unless (← IO.FS.readFile file) == ClaimFile.render claim do
    throw <| IO.userError s!"{file} is not written the way Matchmark writes it"
  let file := dir / "certificate.json"
  let text ← IO.FS.readFile file
  IO.ofExcept <| ClaimFile.within file.toString do
    let j ← Json.parse text
    unless (← j.getObjVal? "format") == 1 do throw "only format 1 is supported"
    let verdict ← match ← j.getObjValAs? String "verdict" with
      | "equivalent" => pure Verdict.equivalent
      | "different" => pure .different
      | other => throw s!"unknown verdict '{other}'"
    let input ← match j.getObjVal? "input" with
      | .error _ => pure none
      | .ok input => some <$> (← input.getObj?).toList.mapM fun (name, value) =>
          return (← ClaimFile.register name, ← ClaimFile.text ClaimFile.number value)
    return { claim, verdict, input, madeBy := ← j.getObjValAs? String "madeBy" }

end Certificate

end Matchmark
