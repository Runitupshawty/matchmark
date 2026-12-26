/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Tests.Suite

namespace Tests.Different
open Matchmark Matchmark.Prove

def claim (left right : List RV32.Word) (assume : List Cond := [])
    (mayDiffer : List RV32.Reg := []) : Claim := ⟨left, right, assume, mayDiffer⟩

def ret : List RV32.Word := [0x00008067#32]
def result := claim [0x00150513#32, 0x00008067#32] ret
def preserved := claim [0x00140413#32, 0x00008067#32] ret
def target := claim [0x00200093#32, 0x00008067#32] ret [] [1]
def conditioned := claim [0x00153513#32, 0x00008067#32] [0x00000513#32, 0x00008067#32]
  [.eq 10 0]
def hidden := claim [0x00b53533#32, 0x00008067#32] [0x00000513#32, 0x00008067#32]
  [.eq 11 0]
def single := claim [0x800002b7#32, 0x005542b3#32, 0x0012b513#32, 0x00008067#32]
  [0x00000513#32, 0x00008067#32] [] [5, 6, 7, 28, 29, 30, 31]
def ignored := claim [0x00128293#32, 0x00008067#32] ret [] [5]

def runCase (label : String) (c : Claim) (expected : Bool) : IO Result :=
  IO.FS.withTempDir fun dir => do
    let w ← Workshop.setUp dir c []
    let answer ← Different.prove w (if expected then 10 else 1)
    return match answer, expected with
      | .ok _, true => check label true
      | .error e, false => check s!"{label}: {e}" (e.startsWith "no difference on ")
      | .error e, true => check s!"{label}: {e}" false
      | .ok _, false => check s!"{label}: unexpected difference" false

def suite : Suite where
  name := "difference search"
  run := do
    let mut results := []
    for (label, c, expected) in [("result", result, true), ("preserved register", preserved, true),
        ("return address", target, true), ("condition allows", conditioned, true),
        ("condition hides", hidden, false), ("single input", single, true),
        ("ignored register", ignored, false), ("equivalent", claim ret ret, false)] do
      results := (← runCase label c expected) :: results
    return .all results
end Tests.Different
