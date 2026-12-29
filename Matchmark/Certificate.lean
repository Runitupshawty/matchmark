/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Show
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
  claim : Challenge.AnyClaim
  verdict : Verdict
  /-- for the verdict `different`: an input that shows a difference -/
  input : Option Input
  armInput : Option (List (Armv6M.Reg × Armv6M.Word) × Armv6M.Flags) := none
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
  let rows := (Show.rows input.bytes).map fun (address, row) => (s!"0x{address.toHex}", .str (Show.hex row))
  .mkObj <| (input.registers.map fun (reg, value) => (ClaimFile.regName reg, .str s!"0x{value.toHex}")) ++
    if rows.isEmpty then [] else [("memory", .mkObj rows)]

/-- The bytes of a row such as `01 00 ff`. -/
def rowBytes (row : String) : Except String (List (BitVec 8)) :=
  (row.splitOn " ").mapM fun byte =>
    match ClaimFile.digits 16 byte with
    | some value => if byte.length = 2 then .ok (.ofNat 8 value) else .error s!"'{byte}' is not a byte such as 0f"
    | none => .error s!"'{byte}' is not a byte such as 0f"

/-- The input that `inputJson` writes in this way. -/
def readInput (json : Json) : Except String Input := do
  let (memory, registers) := (← json.getObj?).toList.partition fun (name, _) => name == "memory"
  let registers ← registers.mapM fun (name, value) =>
    return (← ClaimFile.register name, ← ClaimFile.text ClaimFile.number value)
  let rows ← memory.flatMapM fun (_, rows) => return (← rows.getObj?).toList
  let bytes ← rows.flatMapM fun (address, row) => do
    let address ← ClaimFile.number address
    return (← ClaimFile.text rowBytes row).mapIdx fun i byte => (address + .ofNat 32 i, byte)
  return { registers, bytes }

/-- What has to be true besides the proof for the verdict to hold on a real processor. -/
def takesForGranted : List String := [
  "The processor carries out these instructions as Matchmark/Trusted/RV32.lean says.",
  "The code is entered at its first instruction, and nothing else changes the registers meanwhile.",
  "Every input meets the conditions under 'assume' in claim.json.",
  "Whoever calls the code does not rely on the registers under 'mayDiffer' in claim.json."]

def doesNotSay : List String := [
  "How long the code takes.",
  "Whether the code in claim.json is the code in your program."]

def armInputJson (input : List (Armv6M.Reg × Armv6M.Word) × Armv6M.Flags) : Json :=
  .mkObj <| (input.1.map fun (reg, value) => (ClaimFile.armRegName reg, .str s!"0x{value.toHex}")) ++
    [("N", toJson input.2.n), ("Z", toJson input.2.z), ("C", toJson input.2.c), ("V", toJson input.2.v)]

def grantedFor : Challenge.AnyClaim → List String
  | .rv32 c => takesForGranted ++ if c.memory.isEmpty then [] else
    ["This is plain memory: no devices, no other threads and no interrupts, and the code does not change itself."]
  | .armv6m _ => [
    "The processor carries out these instructions as Matchmark/Trusted/Armv6M.lean says.",
    "The code is entered in Thumb state at its first instruction, and nothing else changes its state meanwhile.",
    "The State and results section of docs/design/cortex-m.md says what is left out about exceptions.",
    "Every input meets the conditions under 'assume' in claim.json.",
    "Whoever calls the code does not rely on the registers under 'mayDiffer' in claim.json."]
  | .calls c => [
    "The processor carries out these instructions as Matchmark/Trusted/RV32.lean says.",
    "Each side is entered at its first instruction, and nothing but the functions under 'calls' in claim.json " ++
      "changes its state meanwhile.",
    "This is plain memory: no devices, no other threads and no interrupts, and the code does not change itself.",
    "Whoever calls the code relies only on what the description of the function in claim.json names."] ++
    c.calls.map fun f =>
      s!"The function {(Json.str f.name).compress} meets its description under 'calls' in claim.json, " ++
        "as the section on what the answer takes for granted in docs/design/calls.md says."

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
  IO.FS.writeFile (dir / "claim.json") (ClaimFile.renderAny c.claim)
  let input := match c.claim with
    | .rv32 _ => c.input.elim [] fun input => [("input", inputJson input)]
    | .armv6m _ => c.armInput.elim [] fun input => [("input", armInputJson input)]
    | .calls _ => []
  IO.FS.writeFile (dir / "certificate.json") <| (·.pretty ++ "\n") <| Json.mkObj <| [
    ("format", toJson 1),
    ("verdict", toJson (verdictName c.verdict)),
    ("madeBy", toJson c.madeBy),
    ("proofCheckers", toJson checkers),
    ("axioms", toJson Project.axioms),
    ("takesForGranted", toJson (grantedFor c.claim)),
    ("doesNotSay", toJson doesNotSay)] ++ input

/-- Reads a certificate. This only makes sure that there is a proof, and does not check it. -/
def read (dir : FilePath) : IO Certificate := do
  unless ← (proof dir).pathExists do throw <| IO.userError s!"there is no {proof dir}"
  let file := dir / "claim.json"
  let ⟨claim, refused⟩ ← ClaimFile.loadAny file
  if let some reason := refused then throw <| IO.userError s!"{file}: {reason}"
  -- a claim that names other files would not be the same claim everywhere
  unless (← IO.FS.readFile file) == ClaimFile.renderAny claim do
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
    let (input, armInput) ← match j.getObjVal? "input", claim with
      | .error _, _ => pure (none, none)
      | .ok input, .rv32 _ => pure (some (← readInput input), none)
      | .ok input, .armv6m _ => do
        let entries := (← input.getObj?).toList
        let flag (name : String) : Except String Bool := do
          let some value := entries.lookup name | throw s!"input flag {name} is missing"
          value.getBool?
        let flags : Armv6M.Flags := ⟨← flag "N", ← flag "Z", ← flag "C", ← flag "V"⟩
        let regs ← (entries.filter fun (name, _) => !( ["N", "Z", "C", "V"] : List String).contains name).mapM fun (name, value) =>
          return (← ClaimFile.armRegister name, ← ClaimFile.text ClaimFile.number value)
        pure (none, some (regs, flags))
      | .ok _, .calls _ => throw "a claim with calls has no input"
    return { claim, verdict, input, armInput, madeBy := ← j.getObjValAs? String "madeBy" }


end Certificate

end Matchmark
