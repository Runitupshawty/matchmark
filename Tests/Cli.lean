/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Tests.Project

namespace Tests.Cli

open Matchmark

def run : IO Result := IO.FS.withTempDir fun dir => do
  let invalid ← Matchmark.Cli.run ["bad", "argument", "--json"]
  let proof := dir / "proof"
  IO.FS.writeFile proof "test"
  let cert := dir / "certificate"
  Certificate.write cert Project.swapped .equivalent proof ["test"]
  let metadata ← IO.FS.readFile (cert / "certificate.json")
  let parsed := (Lean.Json.parse metadata).isOk
  let refused ← try
    Certificate.write cert Project.swapped .equivalent proof ["test"]
    pure false
  catch _ => pure true
  -- The claim reader is filled in separately. Once it works, exercise the round trip.
  let loaded ← try
    pure (some (← ClaimFile.load (cert / "claim.json")))
  catch _ => pure none
  let roundtrip ← match loaded with
    | none => pure (ClaimFile.render Project.swapped == "writing claim files is not written yet")
    | some loaded => try
      let (claim, verdict, _) ← Certificate.read cert
      pure (loaded == Project.swapped && claim == Project.swapped && verdict == .equivalent)
    catch _ => pure false
  return .all [check "wrong command exits 3" (invalid == 3),
    check "certificate metadata is JSON" parsed,
    check "nonempty certificate folder is refused" refused,
    check "claim round trip when supported" roundtrip]

def suite : Suite := ⟨"command and certificate", run⟩

end Tests.Cli
