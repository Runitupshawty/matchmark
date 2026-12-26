/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Judge
import Tests.Project

namespace Tests.Judge

open Matchmark Matchmark.Prove

private def accepted : Judge.Outcome → Bool
  | .accepted _ => true
  | _ => false

def differing : Claim where
  left := [0x00008067#32]
  right := [0x00100513#32, 0x00008067#32]
  assume := []
  mayDiffer := []

def differingProof : Draft where
  verdict := .different
  proof :=
"  refine ⟨fun _ => 0#32, ⟨0#32, fun _ => 0#32⟩, ⟨0#32, write (fun _ => 0#32) 10#5 1#32⟩, ?_, ?_, ?_, ?_⟩
  · intro c hc; cases hc
  · rfl
  · rfl
  · intro h
    have eq := h.2 10#5 (by decide)
    simp [RV32.read, RV32.write] at eq"

def run : IO Result := IO.FS.withTempDir fun dir => do
  let w ← Workshop.setUp dir Project.swapped []
  let .ok proof ← w.try Project.swappedProof 120
    | return check "honest proof exports" false
  let bytes ← IO.FS.readBinFile proof
  let saved := dir / "saved.export"
  IO.FS.writeBinFile saved bytes
  let .ok sorryProof ← w.try { Project.swappedProof with proof := "  sorry" } 120
    | return check "forged proof exports" false
  let forged := dir / "forged.export"
  IO.FS.writeBinFile forged (← IO.FS.readBinFile sorryProof)
  let .ok axiomProof ← w.try { Project.swappedProof with
      lemmas := "axiom invented : claim.Equivalent", proof := "  exact invented" } 120
    | return check "axiom proof exports" false
  let axiomFile := dir / "axiom.export"
  IO.FS.writeBinFile axiomFile (← IO.FS.readBinFile axiomProof)
  let truncated := dir / "truncated.export"
  IO.FS.writeBinFile truncated (bytes.extract 0 (bytes.size / 2))
  let empty := dir / "empty.export"
  IO.FS.writeFile empty ""
  let garbage := dir / "garbage.export"
  IO.FS.writeFile garbage "not an export"
  let changedDir := dir / "changed-model"
  let changed ← Workshop.setUp changedDir Project.swapped []
  let model := (include_str "../Matchmark/Trusted/RV32.lean").replace
    "if i = 0#5 then 0#32 else r i" "if i = 0#5 then 1#32 else r i"
  Project.writeFile changedDir "Matchmark/Trusted/RV32.lean" model
  let changedProof ← match ← changed.try Project.swappedProof 120 with
    | .ok path => pure path
    | .error e => return check s!"changed-model proof exports: {e}" false
  let otherDir := dir / "different"
  let dw ← Workshop.setUp otherDir differing []
  let differentProof ← match ← dw.try differingProof 120 with
    | .ok path => pure path
    | .error e => return check s!"different proof exports: {e}" false
  let jobs : List (String × Claim × Verdict × System.FilePath × Bool) := [
    ("honest different proof", differing, .different, differentProof, true),
    ("honest proof", Project.swapped, .equivalent, saved, true),
    ("changed processor model", Project.swapped, .equivalent, changedProof, false),
    ("additional axiom", Project.swapped, .equivalent, axiomFile, false),
    ("proof with sorry", Project.swapped, .equivalent, forged, false),
    ("another claim", { Project.swapped with mayDiffer := [10#5] }, .equivalent, saved, false),
    ("other verdict", Project.swapped, .different, saved, false),
    ("cut-off export", Project.swapped, .equivalent, truncated, false),
    ("empty export", Project.swapped, .equivalent, empty, false),
    ("garbage export", Project.swapped, .equivalent, garbage, false)]
  let tasks ← jobs.mapM fun (label, claim, verdict, path, expected) => do
    let task ← IO.asTask (Judge.judge claim verdict path 60) .dedicated
    pure (label, expected, task)
  let results := tasks.map fun (label, expected, task) =>
    match task.get with
    | .ok outcome => check s!"{label}: {repr outcome}" (accepted outcome == expected)
    | .error e => check s!"{label}: {e}" false
  return .all (results ++ [
    check "accepted report must name checkers" (!(Judge.checkers "{\"judgement\":\"accepted\",\"report\":{\"kernel_reports\":{}}}").isOk),
    check "malformed report is not accepted" (!(Judge.checkers "garbage").isOk)])

def suite : Suite := ⟨"judge", run⟩

end Tests.Judge
