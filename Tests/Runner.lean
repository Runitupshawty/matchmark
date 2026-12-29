/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Suite

namespace Tests.Runner

def suite : Suite where
  name := "test runner"
  run _ := do
    let executable ← IO.appPath
    let run (args : Array String) := IO.Process.output { cmd := executable.toString, args }
    let selected ← run #["decode", "text for people"]
    let invalid ← run #["decode", "not a group"]
    let parts ← ["0/4", "5/4", "1/2", "1"].mapM fun part => run #["--part", part]
    return .all [
      check "only named groups run" (selected.exitCode == 0 && selected.stdout.contains "decode:" &&
        selected.stdout.contains "text for people:" && !(selected.stdout.contains "command:")),
      check "unknown group is rejected before any run" (invalid.exitCode == 1 &&
        invalid.stdout == "" && invalid.stderr.contains "not a group" && invalid.stderr.contains "decode"),
      check "a part that does not exist is rejected before any run" (parts.all fun part =>
        part.exitCode == 1 && part.stdout == "" && part.stderr.contains "The tests have 4 parts")]

end Tests.Runner
