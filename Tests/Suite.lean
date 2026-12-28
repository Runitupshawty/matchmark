/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32

namespace Tests

/-- Most code in the tests has only 32-bit instructions, and is written as a list of words. -/
instance : Coe (List Matchmark.RV32.Word) (List Matchmark.RV32.Encoded) := ⟨(·.map .word)⟩

/-- What a group of checks found. -/
structure Result where
  /-- how many checks ran -/
  count : Nat
  /-- one line for each check that failed -/
  failures : List String

/-- A named group of checks. -/
structure Suite where
  name : String
  /-- a function, so that what the checks need is worked out in the group and not when the program starts -/
  run : Unit → IO Result

/-- One check for a `Result`: `label` is reported when `ok` is false. -/
def check (label : String) (ok : Bool) : Result :=
  { count := 1, failures := if ok then [] else [label] }

def Result.all (rs : List Result) : Result :=
  { count := (rs.map (·.count)).sum, failures := rs.flatMap (·.failures) }

end Tests
