/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean.Data.Json
import Matchmark.Trusted.Project

/-!
# The judge

Finds out whether a proposed proof really proves a verdict. The work is done by
`lake comparator`, the judge that comes with Lean. It gets a fresh folder with the statement,
written from the claim and the verdict, and the exported proof. It then

1. compares the statement with the one that was proved, and every definition that it uses,
2. refuses a proof that uses other axioms than the permitted ones, and
3. lets several proof checkers, Lean's own kernel among them, go through the whole proof.

An exported proof is only data: nothing in it is ever run.
-/

set_option autoImplicit false

namespace Matchmark.Judge

open Lean (Json)
open System (FilePath)

inductive Outcome
  /-- the proof is good; the proof checkers that went through it -/
  | accepted (checkers : List String)
  /-- the proof is not good -/
  | rejected (reason : String)
  /-- the judge could not do its work, so nothing is known about the proof -/
  | notJudged (reason : String)
  deriving Repr

/-- How long one command may take. -/
def seconds : Nat := 300

/-- What stands in the way of judging proofs on this computer, if anything. -/
def ready : IO (Option String) :=
  IO.FS.withTempDir fun dir => do
    Project.write dir
    let wanted := (include_str "../../lean-toolchain").trimAscii.toString
    let hint := "Install Lean with elan: https://github.com/leanprover/elan"
    match ← (Project.run dir "lake" #["--version"] seconds).toBaseIO with
    | .error e => return some s!"lake does not run here: {e}. {hint}"
    | .ok none => return some s!"lake did not answer within {seconds} seconds"
    | .ok (some answer) =>
      let version := answer.out.trimAscii.toString
      if answer.code != 0 then
        return some s!"lake does not run here: {answer.err.trimAscii} {hint}"
      else if !version.endsWith s!"(Lean version {(wanted.splitOn ":v").getLast!})" then
        return some s!"{wanted} is needed here, but lake says: {version}"
      else return none

/-- The task for `lake comparator`. -/
def task : Json := .mkObj [
  ("challenge_module", .str "Challenge"),
  ("solution_module", .str "Solution"),
  ("theorem_names", .arr #[.str "verdict"]),
  ("definition_names", .arr #[]),
  ("permitted_axioms", .arr (Project.axioms.map Json.str).toArray)]

/-- Whether a step of the judge's work went well: `success`, `failure` or `skipped`. -/
def result (step : Json) : Except String String :=
  step.getObjValAs? String "judgement"

/-- What the judge says about a step. -/
def message (step : Json) : String :=
  let find (keys : List String) : Except String String := do
    (← keys.foldlM (·.getObjVal? ·) step).getStr?
  match find ["output", "str", "string"] <|> find ["output", "proc", "stderr"] with
  | .ok text => text.trimAscii.toString
  | .error _ => "no message"

/-- Reads the judge's report. It is an error if anything in it is not as expected. -/
def read (exitCode : UInt32) (report : String) : Except String Outcome := do
  let report ← Json.parse report
  let step (name : String) := do (← report.getObjVal? "report").getObjVal? name
  for name in ["resolve_dependencies", "build_challenge", "export_challenge"] do
    if (← result (← step name)) != "success" then
      return .notJudged s!"the judge failed at the step {name}: {message (← step name)}"
  if (← result (← step "compare_statements")) == "failure" then
    return .rejected s!"it does not prove this claim: {message (← step "compare_statements")}"
  if (← result (← step "check_axioms")) == "failure" then
    return .rejected s!"it takes too much for granted: {message (← step "check_axioms")}"
  let checkers ← (← step "kernel_reports").getObj?
  let refusing ← checkers.toList.filterM fun (_, step) => return (← result step) == "failure"
  unless refusing.isEmpty do
    return .rejected s!"these proof checkers refuse it: {", ".intercalate (refusing.map (·.1))}"
  -- nothing failed, but accepting takes more than that
  let steps := [← step "compare_statements", ← step "check_axioms"] ++ checkers.toList.map (·.2)
  unless ← steps.allM fun step => return (← result step) == "success" do
    throw "a step was left out"
  unless checkers.contains "Lean default" do throw "Lean's own kernel is not in it"
  unless ["Lean default", "Lean paranoid", "con-leche", "con-ron", "lean4lean", "nanoda"].all
      checkers.contains do throw "a required proof checker is missing"
  unless (← result report) == "accepted" && exitCode == 0 do throw s!"exit code {exitCode}"
  return .accepted (checkers.toList.map (·.1))

/-- Finds out whether an exported proof proves this verdict for this claim. -/
def judgeFor (c : Challenge.AnyClaim) (v : Verdict) (exported : FilePath) : IO Outcome := do
  if let some reason ← ready then return .notJudged reason
  IO.FS.withTempDir fun dir => do
    Project.write dir
    Project.writeFile dir "Challenge.lean" (Challenge.sourceFor c v)
    Project.writeFile dir "comparator.json" task.pretty
    IO.FS.writeBinFile (dir / "proof.export") (← IO.FS.readBinFile exported)
    -- The sandbox is for proofs that come as Lean source and have to be built. This one does not.
    let some output ← Project.run dir "lake" #["comparator", "--config", "comparator.json",
        "--solution-from-export", "proof.export", "--paranoid", "--inadvisably-no-sandbox",
        "--json"] seconds
      | return .notJudged s!"the judge did not finish within {seconds} seconds"
    match read output.code output.out with
    | .ok outcome => return outcome
    | .error e => return .notJudged s!"the judge's report cannot be used: {e} {output.err}"

/-- Judge a RISC-V claim. -/
def judge (c : Claim) (v : Verdict) (exported : FilePath) : IO Outcome :=
  judgeFor (.rv32 c) v exported

end Matchmark.Judge
