/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Tests.Code

/-!
# Parts of memory with given numbers

The searches, the proofs, the judge and the text for people, for claims that say what some bytes hold.
-/

namespace Tests.Known

open Matchmark Matchmark.Prove RV32 Code

private def table : Part := ⟨a0, 0, 16, .read⟩
/-- a part that the code does not use -/
private def other : Part := ⟨a2, 0, 16, .read⟩

/-- `table[i & 3]` from four words at `a0`, with `i` in `a1`, against `i & 3` itself. -/
private def lookup (words : List Word) : Claim :=
  { inMemory [table, other] [andi a1 a1 3, slli a1 a1 2, add a0 a0 a1, lw a0 0 a0] [andi a0 a1 3] [a1]
      [fourAt a0, fourAt a2, .apart table other] with
    known := [⟨a0, 0, ClaimFile.wordBytes words⟩] }

/-- The same table, read with the shift first. The results are the same whatever the table holds. -/
private def reordered (words : List Word) : Claim :=
  { lookup words with right := [slli a1 a1 2, andi a1 a1 12, add a0 a0 a1, lw a0 0 a0, 0x00008067#32] }

/-- A claim with two parts at `a0` that share four bytes, and code that loads the word at `a0 + 8`. -/
private def sharing (first second : List Word) : Claim :=
  { inMemory [⟨a0, 0, 8, .read⟩, ⟨a0, 4, 8, .read⟩] [lw a0 8 a0] [addi a0 zero 5] with
    known := [⟨a0, 0, ClaimFile.wordBytes first⟩, ⟨a0, 4, ClaimFile.wordBytes second⟩] }

/-- Two parts whose registers have to equal numbers, so that they share four bytes. -/
private def fixedSharing : Claim :=
  { inMemory [⟨a0, 0, 8, .read⟩, ⟨a1, 0, 8, .read⟩] [lw a0 0 a1] [addi a0 zero 2] [] [.eq a0 0x1000, .eq a1 0x1004] with
    known := [⟨a0, 0, ClaimFile.wordBytes [1, 2]⟩, ⟨a1, 0, ClaimFile.wordBytes [3, 4]⟩] }

private def counts (c : Claim) (input : Input) : Bool := decide (c.Allows input.state)

/-- What the search proposes, with a proof that the judge accepts. -/
private def judged (c : Claim) (seconds : Nat := 120) :
    IO (Except String (Verdict × Option Input × System.FilePath)) := IO.FS.withTempDir fun dir => do
  let proposal ← proposeRv c dir seconds
  let (verdict, input, exported) ← match proposal with
    | .equivalent exported => pure (Verdict.equivalent, none, exported)
    | .different input exported => pure (.different, some input, exported)
    | .armDifferent .. => return .error "a proof about Arm code"
    | .callsDifferent .. => return .error "a proof about calls"
    | .none reason => return .error reason
  -- the folder goes away, so the proof is kept elsewhere
  let kept ← IO.FS.createTempFile
  IO.FS.writeBinFile kept.2 (← IO.FS.readBinFile exported)
  kept.1.flush
  match ← Judge.judge c verdict kept.2 with
  | .accepted _ => return .ok (verdict, input, kept.2)
  | .rejected reason | .notJudged reason => return .error reason

private def rejection (c : Claim) (v : Verdict) (exported : System.FilePath) : IO String := do
  match ← Judge.judge c v exported with
  | .rejected reason => return reason
  | .accepted _ => return "accepted"
  | .notJudged reason => return s!"not judged: {reason}"

def suite : Suite where
  name := "given numbers"
  run _ := do
    let wrong := lookup [0, 1, 2, 4]
    let right := lookup [0, 1, 2, 3]
    -- a difference because of one number, and the claims that its proof is not for
    let difference ← judged wrong
    let refusals ← match difference with
      | .ok (_, _, exported) =>
        let bytes := ClaimFile.wordBytes [0, 1, 2, 4]
        let others : List (String × Claim) := [
          ("one other number", lookup [0, 1, 2, 5]),
          ("one number fewer", { wrong with known := [⟨a0, 0, bytes.dropLast⟩] }),
          ("the numbers at another part", { wrong with known := [⟨a2, 0, bytes⟩] }),
          ("no numbers", { wrong with known := [] })]
        others.mapM fun (label, c) => do
          let reason ← rejection c .different exported
          return check s!"a proof for given numbers is refused for a claim with {label}: {reason}" <|
            reason.contains "it does not prove this claim: Const does not match between challenge and target 'claim'"
      | .error _ => pure []
    let differenceRight := match difference with
      | .ok (.different, some input, _) =>
        counts wrong input && !(Cli.differences wrong input).isEmpty &&
          (Show.input wrong input).contains "the given numbers in their parts"
      | _ => false
    -- the same only because of the numbers: a proof leaves them out
    let onlyBecause ← judged right 30
    let onlyBecauseRight := match onlyBecause with
      | .error reason => reason.contains "A proof leaves out the numbers that the claim gives for memory"
      | .ok _ => false
    -- the same whatever the numbers
    let always ← judged (reordered [0, 1, 2, 4])
    -- the trial inputs hold the numbers
    let trials ← Different.find right 300
    let tried := trials.longest ++ trials.lateInput.toList ++ trials.outsideInput.toList
    let far : Input := { registers := [(a0, 0x5000), (a1, 7), (a2, 0x9000)], bytes := [(0x500c, 9), (0x5010, 1)] }
    let simple := Different.simplify wrong far
    let moved := MemoryDifferent.apart wrong { registers := [(a0, 0x40), (a2, 0x48)] }
    -- parts that share bytes
    let clash := sharing [1, 2] [3, 4]
    let agree := sharing [1, 2] [2, 4]
    let agreeing ← judged agree
    let scope := Show.scope wrong
    let json := (Lean.Json.mkObj (Cli.givenJson (.rv32 wrong))).compress
    return .all <| refusals ++ [
      check s!"a difference because of one number is found and proved: {repr difference}" differenceRight,
      check s!"four given numbers are refused if the proof is lost: {refusals.length}" (refusals.length == 4),
      check s!"a pair that is the same only because of the numbers gets no verdict: {repr onlyBecause}"
        onlyBecauseRight,
      check s!"a pair that is the same for all numbers is equivalent: {repr always}"
        (always matches .ok (.equivalent, _, _)),
      check s!"the trial inputs hold the given numbers: {tried.length}" (!tried.isEmpty && tried.all (counts right)),
      check s!"a simpler input holds the given numbers: {repr simple}" (simple.any (counts wrong)),
      check s!"parts that move take their numbers with them: {repr moved}" (counts wrong moved),
      check s!"two parts with different numbers in one byte allow no input: {obstacle clash}" <|
        (obstacle clash).any (·.startsWith "no input counts"),
      check s!"so do parts at registers that equal numbers: {obstacle fixedSharing}" <|
        (obstacle fixedSharing).any (·.startsWith "no input counts"),
      check s!"two parts that agree in the bytes they share are fine: {repr agreeing}"
        ((obstacle agree).isNone && agreeing matches .ok (.different, _, _)),
      check s!"the scope names the part with given numbers: {scope}" <|
        scope.contains "16 bytes from a0: read, 16 bytes hold given numbers" &&
          scope.contains "in which the parts with given numbers hold them" && !scope.contains "from a2: read, 16",
      check s!"the JSON names the part with given numbers: {json}"
        (json == "{\"givenNumbers\":[{\"bytes\":16,\"part\":\"16 bytes from a0\"}]}")]

end Tests.Known
