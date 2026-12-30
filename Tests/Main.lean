/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Tests.Apart
import Tests.ArmDifferent
import Tests.ArmEquivalent
import Tests.ArmImage
import Tests.ArmClaim
import Tests.ArmModelCheck
import Tests.ArmDecode
import Tests.ArmStep
import Tests.Builds
import Tests.CallDifferent
import Tests.CallEquivalent
import Tests.CallRuns
import Tests.Calls
import Tests.Cells
import Tests.Choice
import Tests.ClaimFile
import Tests.Cli
import Tests.Compressed
import Tests.Decode
import Tests.Different
import Tests.Elf
import Tests.Equivalent
import Tests.Fast
import Tests.Input
import Tests.InStep
import Tests.Judge
import Tests.JudgeCalls
import Tests.Kept
import Tests.Known
import Tests.Little
import Tests.Load
import Tests.Loops
import Tests.Memory
import Tests.MemoryDifferent
import Tests.Mixes
import Tests.ModelCheck
import Tests.NoVerdict
import Tests.Paths
import Tests.Place
import Tests.Rounds
import Tests.Plan
import Tests.Project
import Tests.Runner
import Tests.Show
import Tests.Step
import Tests.Tables
import Tests.Turns
import Tests.VariableDifferent
import Tests.Variables

namespace Tests

/-- Every group of checks, in parts that take about the same time. GitHub runs the parts on different
computers, so a group that takes long belongs in the part with the least work. -/
def parts : List (List Suite) := [
  [InStep.pairsSuite, ArmImage.suite],
  [Cli.suite, ArmModelCheck.suite, ModelCheck.suite, ArmDecode.suite, Decode.suite, ArmStep.suite,
    Step.suite, CallRuns.suite],
  [Rounds.suite, Little.suite],
  [ArmDifferent.suite, ArmEquivalent.suite, Builds.suite, CallDifferent.suite, CallEquivalent.suite,
    Cells.suite, ClaimFile.suite, Different.suite, Elf.suite, Equivalent.suite, Fast.suite,
    Input.suite, Judge.suite, JudgeCalls.suite, Kept.suite, Known.suite, Load.suite, Loops.suite,
    InStep.suite, Memory.suite, MemoryDifferent.suite, Mixes.suite, NoVerdict.suite, Paths.suite,
    Place.suite, Plan.suite, Project.suite, Runner.suite, Show.suite, Tables.suite, Turns.suite,
    Apart.suite, VariableDifferent.suite]]

/-- Every group of checks that `lake test` runs. They run at the same time. -/
def suites : List Suite := parts.flatten

/-- The groups of the part with a name such as `1/4`. The name says how many parts there are, so that
whoever runs them one by one cannot miss a part that was added later. -/
def part? (name : String) : Option (List Suite) :=
  (parts.zipIdx 1).findSome? fun (groups, number) =>
    if name == s!"{number}/{parts.length}" then some groups else none

def runAll (selected : List Suite) : IO UInt32 := do
  let running ← selected.mapM fun s => return (s, ← IO.asTask (s.run ()) .dedicated)
  let mut failed := 0
  for (s, task) in running do
    let result := match task.get with
      | .ok r => r
      | .error e => { count := 1, failures := [s!"stopped by an error: {e}"] }
    -- a group that checked nothing is a mistake in the group
    let failures := if result.count = 0 then ["no checks ran"] else result.failures
    IO.println s!"{s.name}: {result.count} checks, {failures.length} failed"
    for f in failures do
      IO.eprintln s!"  FAIL {f}"
    failed := failed + failures.length
  return if failed = 0 then 0 else 1

end Tests

def main (args : List String) : IO UInt32 := do
  if let "--part" :: names := args then
    let [name] := names | IO.eprintln "--part takes one part, such as 1/4"; return 1
    let some groups := Tests.part? name
      | IO.eprintln s!"There is no part {name}. The tests have {Tests.parts.length} parts."; return 1
    return ← Tests.runAll groups
  let unknown := args.filter fun name => !(Tests.suites.any fun s => s.name == name)
  if !unknown.isEmpty then
    IO.eprintln s!"Unknown test group: {String.intercalate ", " unknown}. Available groups: {String.intercalate ", " (Tests.suites.map (·.name))}"
    return 1
  Tests.runAll <| if args.isEmpty then Tests.suites else Tests.suites.filter fun s => args.contains s.name
