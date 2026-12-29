/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Workshop
import Matchmark.Trusted.Judge
import Matchmark.Cli
import Tests.CallPairs
import Tests.Cli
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
def plain : Claim := ⟨[0x00000013#32], [0x00000013#32], [.eq 1#5 2#32], [3#5], [], []⟩

/-- The statement of a claim without calls stays as it is, and names come out as Lean strings. -/
def written : Result := .all [
  check "the statement of a claim without calls changed" <| Challenge.sourceFor (.rv32 plain) .equivalent ==
    "import Matchmark.Trusted.Claim\n\nopen Matchmark Matchmark.RV32\n\ndef claim : Claim where\n" ++
    "  left := [0x00000013#32]\n  right := [0x00000013#32]\n  assume := [.eq 1#5 0x00000002#32]\n" ++
    "  mayDiffer := [3#5]\n\ntheorem verdict : claim.Equivalent := by\n  sorry\n",
  check "the statement of a difference without calls changed" <|
    Challenge.sourceFor (.rv32 plain) .different == Challenge.source plain .different,
  check "a name is not written as a Lean string" <| Challenge.string "a\"\\\n\u0000\u0085\u2028é𝄞" ==
    "\"a\\\"\\\\\\u000a\\u0000\\u0085\\u2028\\u00e9𝄞\""]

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
  let compiled ← try (← Workshop.setUpCalls dir c).try { verdict := .equivalent, lemmas, proof := "  sorry" } 300
    catch e => pure (.error e.toString)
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

/-- Certificates for the two proofs, checked again with `matchmark recheck`. -/
def certificates (dir : FilePath) (same order : FilePath) : IO Result := do
  let certify (name : String) (c : Calls.Claim) (v : Verdict) (file : FilePath) : IO FilePath := do
    Certificate.write (dir / name) ⟨.calls c, v, none, none, Certificate.thisProgram⟩ ["Lean default"] file
    return dir / name
  let sameCertificate ← certify "same-certificate" Tests.Calls.twice .equivalent same
  let orderCertificate ← certify "order-certificate" Tests.Calls.otherOrder .different order
  let respond (args : List String) := Cli.respond args (say := fun _ => pure ())
  let claimFile (name : String) (c : Calls.Claim) : IO String := do
    IO.FS.writeFile (dir / name) (ClaimFile.renderAny (.calls c))
    return (dir / name).toString
  let twiceFile ← claimFile "twice.json" Tests.Calls.twice
  let orderFile ← claimFile "order.json" Tests.Calls.otherOrder
  let changed (certificate : FilePath) (name old new : String) : IO String := do
    Tests.Cli.tamper certificate (dir / name) "claim.json" (Tests.Cli.swap old new)
    return (dir / name).toString
  -- one byte of an instruction, and one byte of the name of a function that is only named
  let otherCode ← changed sameCertificate "other-code" "\"00151513\"" "\"00251513\""
  let otherName ← changed orderCertificate "other-name" "\"name\": \"h\"" "\"name\": \"i\""
  Tests.Cli.tamper sameCertificate (dir / "with-input") "certificate.json" fun text =>
    some (text.replace "\"verdict\"" "\"input\": {\"a0\": \"0x1\"}, \"verdict\"")
  let granted ← IO.FS.readFile (sameCertificate / "certificate.json")
  let found := (dir / "found").toString
  let noGood := "The proof is no good: it does not prove this claim: "
  return .all [
    Tests.Cli.expect "recheck the same calls" (← respond ["recheck", sameCertificate.toString]) "equivalent" 0
      "Compared function: f",
    Tests.Cli.expect "recheck calls in the other order" (← respond ["recheck", orderCertificate.toString])
      "different" 1,
    Tests.Cli.expect "recheck the same calls for its claim file"
      (← respond ["recheck", sameCertificate.toString, "--claim", twiceFile]) "equivalent" 0,
    Tests.Cli.expect "recheck the other order for its claim file"
      (← respond ["recheck", orderCertificate.toString, "--claim", orderFile]) "different" 1,
    Tests.Cli.expect "recheck the same calls for another claim file"
      (← respond ["recheck", sameCertificate.toString, "--claim", orderFile]) "rejected" 2
      "The certificate is not for the claim in ",
    Tests.Cli.expect "recheck with another byte of code" (← respond ["recheck", otherCode]) "rejected" 2 noGood,
    Tests.Cli.expect "recheck with another byte in a name" (← respond ["recheck", otherName]) "rejected" 2 noGood,
    Tests.Cli.expect "recheck with an input" (← respond ["recheck", (dir / "with-input").toString]) "rejected" 2
      "a claim with calls has no input",
    check s!"the certificate names what it takes for granted about g:\n{granted}"
      (granted.contains "The function \\\"g\\\" meets its description" && !granted.contains "\"input\""),
    Tests.Cli.expect "compare writes a certificate for the same calls"
      (← respond ["compare", twiceFile, "--certificate", found]) "equivalent" 0,
    Tests.Cli.expect "recheck the certificate of compare" (← respond ["recheck", found, "--claim", twiceFile])
      "equivalent" 0]

def suite : Suite where
  name := "judge-calls"
  run _ := IO.FS.withTempDir fun dir => do
    let proof (name : String) (c : Calls.Claim) (d : Draft) := IO.asTask do
      try (← Workshop.setUpCalls (dir / name) c).try d 300 catch e => pure (.error e.toString)
    let same ← proof "same" Tests.Calls.twice (pairDraft .equivalent "Tests.Calls.same_calls")
    let order ← proof "order" Tests.Calls.otherOrder (pairDraft .different "Tests.Calls.other_order")
    let statements ← sideBySide [
      roundTrip (dir / "every-field") everyField,
      roundTrip (dir / "twice") Tests.Calls.twice,
      withoutCalls (dir / "without-calls"),
      pure written]
    -- a proof that does not compile against the statement of its own claim fails the group; the rest needs both
    let same ← IO.ofExcept same.get
    let order ← IO.ofExcept order.get
    let (.ok same, .ok order) := (same, order)
      | let error := fun | Except.error e => e | .ok _ => ""
        return .all [statements,
          check s!"a proof about calls does not compile against its claim: {error same}{error order}" false]
    let accepted := "accepted: [Lean default, "
    let judge (label : String) (c : Calls.Claim) (v : Verdict) (file : FilePath) (expected : String) :
        IO Result := do
      let answer := Tests.Judge.describe (.ok (← Judge.judgeFor (.calls c) v file))
      return check s!"{label}: {answer}" (answer.startsWith expected)
    let other := "rejected: it does not prove this claim: "
    let twice := Tests.Calls.twice
    let g := Tests.Calls.gNumber
    let withG (label : String) (g' : Calls.Function) :=
      judge s!"the proof for another {label} of g" { twice with calls := [g'] } .equivalent same other
    let checks ← sideBySide [
      judge "the same calls" twice .equivalent same accepted,
      judge "calls in the other order" Tests.Calls.otherOrder .different order accepted,
      judge "the proof of a difference for the other verdict" Tests.Calls.otherOrder .equivalent order other,
      judge "the proof for another instruction" { twice with
        left := twice.left.map fun p => { p with code := p.code.set 2 (.word 0x00251513#32) } } .equivalent same other,
      judge "the proof for code at another address" { twice with
        right := twice.right.map fun p => { p with start := p.start + 4#32 } } .equivalent same other,
      judge "the proof with left and right exchanged" { twice with left := twice.right, right := twice.left }
        .equivalent same other,
      judge "the proof for another name of the compared function" { twice with function.name := "f2" }
        .equivalent same other,
      judge "the proof without the named function" { twice with calls := [] } .equivalent same other,
      judge "the proof with the named function twice" { twice with calls := [g, g] } .equivalent same other,
      judge "the proof of a difference with the calls in another order"
        { Tests.Calls.otherOrder with calls := Tests.Calls.otherOrder.calls.reverse } .different order other,
      withG "name" { g with name := "h" },
      withG "left address" { g with left := g.left + 4#32 },
      withG "right address" { g with right := g.right + 4#32 },
      withG "list of arguments" { g with args := [10#5, 11#5] },
      withG "list of registers that it may read" { g with mayRead := [11#5] },
      withG "list of results" { g with results := [10#5, 11#5] },
      withG "list of memory" { g with memory := [⟨10#5, 0#32, 4, .read⟩] },
      withG "list of conditions" { g with assume := [.multipleOf 10#5 2] },
      withG "stack" { g with stack := g.stack + 1 },
      withG "answer to whether it returns" { g with returns := false }]
    return .all [statements, checks, ← certificates dir same order]

end Tests.JudgeCalls
