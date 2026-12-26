/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean
import Matchmark.Trusted.Project

set_option autoImplicit false

namespace Matchmark.Judge

open Lean System

inductive Outcome where
  | accepted (checkers : List String)
  | rejected (reason : String)
  | notJudged (reason : String)
  deriving Repr

def config : String := (Json.mkObj [
  ("challenge_module", toJson ("Challenge" : String)),
  ("solution_module", toJson ("Solution" : String)),
  ("theorem_names", toJson (["verdict"] : List String)),
  ("definition_names", toJson ([] : List String)),
  ("permitted_axioms", toJson Project.axioms)]).compress

/-- Require a readable, accepted report and successful named checkers. -/
def checkers (text : String) : Except String (List String) := do
  let j ← Json.parse text
  unless (← (← j.getObjVal? "judgement").getStr?) == "accepted" do
    throw "the report does not say accepted"
  let report ← j.getObjVal? "report"
  let kernels ← (← report.getObjVal? "kernel_reports").getObj?
  let entries := kernels.toList
  if entries.isEmpty then throw "the report names no checkers"
  entries.mapM fun (name, result) => do
    unless (← (← result.getObjVal? "judgement").getStr?) == "success" do
      throw s!"checker {name} did not succeed"
    pure name

/-- Judge only the statement generated from the supplied claim and verdict. -/
def judge (c : Claim) (v : Verdict) (exported : FilePath) (seconds : Nat) : IO Outcome := do
  try
    IO.FS.withTempDir fun dir => do
      Project.write dir
      Project.writeFile dir "Challenge.lean" (Challenge.source c v)
      let proof ← IO.FS.readBinFile exported
      IO.FS.writeBinFile (dir / "proof.export") proof
      Project.writeFile dir "comparator.json" config
      let some version ← Project.run dir "lean" #["--version"] seconds
        | return .notJudged "Lean version check timed out"
      let expected := (include_str "../../lean-toolchain").trimAscii.toString
      let number := (expected.splitOn ":v").getLast!
      if version.code != 0 || !(version.out.startsWith s!"Lean (version {number},") then
        return .notJudged s!"Lean does not match the pinned toolchain {expected}"
      let some lakeVersion ← Project.run dir "lake" #["--version"] seconds
        | return .notJudged "Lake version check timed out"
      if lakeVersion.code != 0 || !(lakeVersion.out.trimAscii.toString.endsWith s!"(Lean version {number})") then
        return .notJudged s!"Lake does not match the pinned toolchain {expected}"
      let some result ← Project.run dir "lake" #["comparator", "--config", "comparator.json",
          "--paranoid", "--inadvisably-no-sandbox", "--solution-from-export", "proof.export", "--json"] seconds
        | return .notJudged "the judge timed out"
      if result.code == 0 then
        match checkers result.out with
        | .ok names => return .accepted names
        | .error e => return .notJudged s!"unreadable judge report: {e}"
      else if result.code == 1 then
        return .rejected (result.out ++ result.err)
      else
        return .notJudged s!"the judge could not run (exit {result.code}): {result.out}{result.err}"
  catch e =>
    return .notJudged s!"the judge could not run: {e}. Install elan: https://github.com/leanprover/elan"

end Matchmark.Judge
