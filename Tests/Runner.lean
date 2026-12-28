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
    return .all [
      check "only named groups run" (selected.exitCode == 0 && selected.stdout.contains "decode:" &&
        selected.stdout.contains "text for people:" && !(selected.stdout.contains "command:")),
      check "unknown group is rejected before any run" (invalid.exitCode == 1 &&
        invalid.stdout == "" && invalid.stderr.contains "not a group" && invalid.stderr.contains "decode")]

end Tests.Runner
