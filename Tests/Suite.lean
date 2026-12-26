/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

namespace Tests

/-- What a group of checks found. -/
structure Result where
  /-- how many checks ran -/
  count : Nat
  /-- one line for each check that failed -/
  failures : List String

/-- A named group of checks. -/
structure Suite where
  name : String
  run : IO Result

/-- One check for a `Result`: `label` is reported when `ok` is false. -/
def check (label : String) (ok : Bool) : Result :=
  { count := 1, failures := if ok then [] else [label] }

def Result.all (rs : List Result) : Result :=
  { count := (rs.map (·.count)).sum, failures := rs.flatMap (·.failures) }

end Tests
