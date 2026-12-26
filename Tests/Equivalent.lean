/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Equivalent
import Tests.Suite

namespace Tests.Equivalent
open Matchmark Matchmark.Prove RV32

def ret : Word := 0x00008067#32

def runCase (name : String) (c : Claim) (expected : Bool) : IO Result :=
  IO.FS.withTempDir fun dir => do
    let w ← Workshop.setUp dir c Equivalent.library
    let result ← Equivalent.prove w 20
    let helpful := match result with
      | .error reason => reason.contains "Equation for" && reason.contains "solver"
      | .ok _ => true
    return check name (result.isOk == expected && (expected || helpful))

def suite : Suite where
  name := "equivalence search"
  run := do
    let cases : List (String × Claim × Bool) := [
      ("addition commutes", { left := [0x00b50533#32, ret], right := [0x00a58533#32, ret], assume := [], mayDiffer := [] }, true),
      ("assumptions are used", { left := [0x00b50533#32, ret], right := [0x00750513#32, ret], assume := [.eq 11#5 7#32], mayDiffer := [] }, true),
      ("ignored writes are ignored", { left := [0x00100293#32, ret], right := [ret], assume := [], mayDiffer := [5#5] }, true),
      ("negation has a kernel proof", { left := [0x40a00533#32, ret], right := [0xfff54513#32, 0x00150513#32, ret], assume := [], mayDiffer := [] }, true),
      ("zero register ignores writes", { left := [0x00100013#32, ret], right := [ret], assume := [], mayDiffer := [] }, true),
      ("a changed return address is not proved", { left := [0x00208093#32, ret], right := [ret], assume := [], mayDiffer := [] }, false),
      ("a different result is not proved", { left := [0x00150513#32, ret], right := [0x00250513#32, ret], assume := [], mayDiffer := [] }, false),
      ("an unresolved identity has a reason", { left := [0x40a002b3#32, 0x00557533#32, ret], right := [0xfff50293#32, 0xfff2c293#32, 0x00557533#32, ret], assume := [], mayDiffer := [5#5] }, false)]
    let jobs ← cases.mapM fun (name, c, expected) => IO.asTask (runCase name c expected) .dedicated
    let results ← jobs.mapM fun job => IO.ofExcept job.get
    return .all results
end Tests.Equivalent
