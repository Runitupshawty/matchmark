/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean
import Matchmark.Trusted.ClaimFile
import Matchmark.Trusted.Judge
import Matchmark.Prove.Input

set_option autoImplicit false

namespace Matchmark.Certificate

open Lean System

def verdictName : Verdict → String
  | .equivalent => "equivalent"
  | .different => "different"

def write (dir : FilePath) (claim : Claim) (verdict : Verdict) (proof : FilePath)
    (checkers : List String) (input : Option Prove.Input := none) : IO Unit := do
  if ← dir.pathExists then
    unless (← dir.readDir).isEmpty do
      throw <| IO.userError "certificate folder is not empty"
  else IO.FS.createDirAll dir
  let inputJson := toJson (input.map fun xs => xs.map fun p => (p.1.toNat, p.2.toNat))
  let metadata := Json.mkObj [
    ("format", toJson (1 : Nat)), ("verdict", toJson (verdictName verdict)),
    ("matchmark_version", toJson ("0.1.0" : String)),
    ("lean_version", toJson (include_str "../lean-toolchain").trimAscii.toString),
    ("checkers", toJson checkers), ("allowed_axioms", toJson Project.axioms),
    ("takes_for_granted", toJson (["processor model", "conditions of the claim", "Lean kernel"] : List String)),
    ("does_not_say", toJson (["timing", "interrupts", "self-changing code", "instructions outside the model", "whether machine code belongs to source code"] : List String)),
    ("input", inputJson)]
  IO.FS.writeFile (dir / "claim.json") (ClaimFile.render claim)
  IO.FS.writeBinFile (dir / "proof.export") (← IO.FS.readBinFile proof)
  IO.FS.writeFile (dir / "certificate.json") metadata.compress

def read (dir : FilePath) : IO (Claim × Verdict × FilePath) := do
  let text ← IO.FS.readFile (dir / "certificate.json")
  let parsed : Except String Verdict := do
    let j ← Json.parse text
    let format : Nat ← j.getObjValAs? Nat "format"
    unless format == 1 do throw "unsupported certificate format"
    let name ← j.getObjValAs? String "verdict"
    match name with
    | "equivalent" => pure .equivalent
    | "different" => pure .different
    | _ => throw "unknown certificate verdict"
  let verdict ← IO.ofExcept <| parsed.mapError IO.userError
  let claim ← ClaimFile.load (dir / "claim.json")
  return (claim, verdict, dir / "proof.export")

end Matchmark.Certificate
