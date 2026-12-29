/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Workshop
import Matchmark.Trusted.Judge
import Tests.CallPairs
import Tests.Judge

/-!
Claims with calls before the judge: the statement that it is given, the two proofs in `Tests/CallPairs.lean`, and the
same proofs for claims that differ from theirs in one thing.
-/

namespace Tests.JudgeCalls

open Matchmark Matchmark.Prove Samples
open System (FilePath)

/-- A claim with calls in which no field has its default value. The names have characters that Lean escapes. -/
def everyField : Calls.Claim where
  function := { name := "f \"quoted\" \\ back\nline\ttab\u0000\u007f\u0085\u2028é𝄞"
                left := 0x1000#32, right := 0x2002#32, args := [10#5, 11#5], mayRead := [12#5]
                results := [10#5, 11#5]
                memory := [⟨11#5, 0xfffffffc#32, 4, .read⟩, ⟨2#5, 16#32, 8, .write⟩, ⟨12#5, 0#32, 3, .fill⟩,
                  ⟨13#5, 1#32, 2, .scratch⟩]
                assume := [.eq 14#5 7#32, .below 15#5 0x8000#32, .multipleOf 11#5 4,
                  .apart ⟨11#5, 0xfffffffc#32, 4, .read⟩ ⟨2#5, 16#32, 8, .write⟩]
                stack := 48, returns := false }
  left := [⟨0x1000#32, [.word 0x00150513#32, .half 0x4501#16]⟩, ⟨0x3000#32, [.word 0x00008067#32]⟩]
  right := [⟨0x2002#32, [.half 0x8082#16]⟩]
  calls := [{ name := "", left := 0x3000#32, right := 0x4000#32, args := [], results := [] },
    { name := "g\\\"", left := 0x3100#32, right := 0x4100#32, args := [10#5], mayRead := [11#5], results := [10#5]
      memory := [⟨10#5, 0#32, 4, .read⟩], assume := [.multipleOf 10#5 2], stack := 16, returns := false }]

/-- The claim without calls from the statement that the judge has always been given. -/
def plain : Claim := ⟨[0x00000013#32], [0x00000013#32], [.eq 1#5 2#32], [3#5], []⟩

#guard Challenge.sourceFor (.rv32 plain) .equivalent ==
  "import Matchmark.Trusted.Claim\n\nopen Matchmark Matchmark.RV32\n\ndef claim : Claim where\n  left := [0x00000013#32]\n  right := [0x00000013#32]\n  assume := [.eq 1#5 0x00000002#32]\n  mayDiffer := [3#5]\n\ntheorem verdict : claim.Equivalent := by\n  sorry\n"

#guard Challenge.sourceFor (.rv32 plain) .different == Challenge.source plain .different

-- a name as Lean source
#guard Challenge.string "a\"\\\n\u0000\u0085\u2028é𝄞" == "\"a\\\"\\\\\\u000a\\u0000\\u0085\\u2028\\u00e9𝄞\""

/-- The draft for a proof in `Tests/CallPairs.lean`: it gives the claim of the statement to that theorem. -/
def pairDraft (verdict : Verdict) (theoremName : String) : Draft where
  verdict
  imports := ["Tests.CallPairs"]
  proof := s!"  exact {theoremName}"
  modules := [("Tests/CallPairs.lean", include_str "CallPairs.lean")]

/-- Compiles the statement for a claim with a check that the claim it defines is this one. -/
def roundTrip (dir : FilePath) (c : Calls.Claim) : IO Result := do
  let names := (c.function :: c.calls).map (·.name.toList.map Char.toNat)
  let lemmas := "example : claim = (" ++ (reprStr c).replace "\n" " " ++ " : Calls.Claim) := by decide +kernel\n" ++
    s!"example : (claim.function :: claim.calls).map (·.name.toList.map Char.toNat) = {names} := by decide +kernel\n"
  let compiled ← (← Workshop.setUpCalls dir c).try { verdict := .equivalent, lemmas, proof := "  sorry" } 300
  return check s!"the statement does not define the claim that was read: {compiled}" compiled.isOk

/--
Builds the statement of a claim without calls as the judge does, and finds out whether that compiled the definitions
for calls.
-/
def withoutCalls (dir : FilePath) : IO Result := do
  Project.write dir
  Project.writeFile dir "Challenge.lean" (Challenge.sourceFor (.rv32 plain) .equivalent)
  let some out ← Project.run dir "lake" #["build", "Challenge"] 300
    | return check "the statement of a claim without calls was not built within 300 seconds" false
  let built := dir / ".lake" / "build" / "lib" / "lean" / "Matchmark" / "Trusted"
  return .all [
    check s!"the statement of a claim without calls does not build: {out.out}{out.err}" (out.code == 0),
    check "the statement of a claim without calls builds the definitions for calls"
      (!(← (built / "Calls.olean").pathExists) && (← (built / "Claim.olean").pathExists))]

def suite : Suite where
  name := "judge-calls"
  run _ := IO.FS.withTempDir fun dir => do
    let proof (name : String) (c : Calls.Claim) (d : Draft) := IO.asTask <| proofOf do
      (← Workshop.setUpCalls (dir / name) c).try d 300
    let same ← proof "same" Tests.Calls.twice (pairDraft .equivalent "Tests.Calls.same_calls")
    let order ← proof "order" Tests.Calls.otherOrder (pairDraft .different "Tests.Calls.other_order")
    let same ← IO.ofExcept same.get
    let order ← IO.ofExcept order.get
    let accepted := "accepted: [Lean default, "
    let judge (label : String) (c : Calls.Claim) (v : Verdict) (file : FilePath) (expected : String) :
        IO Result := do
      let answer := Tests.Judge.describe (.ok (← Judge.judgeFor (.calls c) v file))
      return check s!"{label}: {answer}" (answer.startsWith expected)
    let checks ← sideBySide [
      roundTrip (dir / "every-field") everyField,
      roundTrip (dir / "twice") Tests.Calls.twice,
      withoutCalls (dir / "without-calls"),
      judge "the same calls" Tests.Calls.twice .equivalent same accepted,
      judge "calls in the other order" Tests.Calls.otherOrder .different order accepted]
    return checks

end Tests.JudgeCalls
