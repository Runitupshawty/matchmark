/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Matchmark.Prove.CallDifferent
import Tests.CallPairs
import Tests.Cli

/-!
The search for differences in code with calls: which pairs it finds a difference for, what the answer shows, and
that `compare` answers `different` only with a proof that the judge accepts.
-/

namespace Tests.CallDifferent

open Matchmark Matchmark.Prove CallDifferent Tests.Calls
open System (FilePath)

/-- A call that is left out: `g();` and nothing -/
def leftOut : Calls.Claim := claim f
  [0xff010113#32, 0x00112623#32, 0x7f9010ef#32, 0x00c12083#32, 0x01010113#32, 0x00008067#32] [0x00008067#32] [g]

/-- Whether the search finds an example for which the check of the proof holds -/
def found (c : Calls.Claim) : IO Bool := do
  let result ← find c 5000
  return result.shown.any fun e => e.holds c && (simplify c e).holds c

/-- The answers of `compare` for claim files with calls -/
def compared (dir : FilePath) : IO Result := do
  let file (name : String) (c : Calls.Claim) : IO String := do
    IO.FS.writeFile (dir / name) (ClaimFile.renderAny (.calls c))
    return (dir / name).toString
  let respond (args : List String) := Cli.respond args (say := fun _ => pure ())
  let leftOutFile ← file "left-out.json" leftOut
  let twiceFile ← file "twice.json" twice
  return .all [
    Tests.Cli.expect "a call that is left out" (← respond ["compare", leftOutFile]) "different" 1
      "At call 1 the left side calls g and the right side nothing, because it returns.",
    Tests.Cli.expect "the same calls" (← respond ["compare", twiceFile]) "unknown" 2 "both sides did the same"]

def suite : Suite where
  name := "find call differences"
  run _ := IO.FS.withTempDir fun dir => do
    let finds (label : String) (c : Calls.Claim) (expected : Bool) : IO Result := do
      let ok := (← found c) == expected
      return check s!"{label}: the search {if expected then "finds no" else "finds a"} difference" ok
    return .all [
      ← finds "a call that is left out" leftOut true,
      ← finds "calls in the other order" otherOrder true,
      ← finds "the same calls around other calculations" twice false,
      ← compared dir]

end Tests.CallDifferent
