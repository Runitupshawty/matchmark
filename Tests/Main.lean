/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Decode

def main : IO UInt32 := do
  let failures := Tests.Decode.failures
  for f in failures do
    IO.eprintln s!"FAIL {f}"
  IO.println s!"{Tests.Decode.count} checks, {failures.length} failed"
  return if failures.isEmpty then 0 else 1
