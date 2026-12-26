/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli

def main (args : List String) : IO UInt32 := do
  let (text, code) ← Matchmark.Cli.respond args
  IO.print text
  return code
