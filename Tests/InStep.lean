/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove
import Matchmark.Prove.InStep
import Matchmark.Trusted.ClaimFile
import Matchmark.Trusted.Judge
import Tests.Judge
import Tests.Loops

/-!
The search for loops in step: the loop starts it finds, the connecting statement it takes from test runs, and the
proof it writes, which the judge has to accept.
-/

namespace Tests.InStep

open Matchmark Matchmark.RV32 Matchmark.Prove Matchmark.Prove.InStep
open System (FilePath)

/-- The statement that `Tests/Loops.lean` proves `inStep` with. -/
def handStatement : Statement where
  rounds := 11#5
  facts := [.linear false 13#5 { perRound := 1#32 },
    .linear true 10#5 { terms := [{ value := .reg 10#5 }], perRound := 4#32 },
    .linear true 14#5 { terms := [{ value := .reg 10#5 }, { factor := 4#32, value := .reg 11#5 }] }, .same 12#5 12#5]
  sameMemory := false
  leftWritten := [12#5, 13#5, 14#5, 15#5]
  rightWritten := [10#5, 12#5, 14#5, 15#5]

/-- What the judge says about a draft for a claim. -/
def judged (dir : FilePath) (c : Claim) (d : Draft) : IO String := do
  match ← (← Workshop.setUp dir c).try d 300 with
  | .error e => return s!"no proof: {e}"
  | .ok file => return Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge c .equivalent file)

/-- The pairs in `Tests/data/loops-in-step`, with the answer of `compare`: loops in step that are equal, and loops that
look alike and are not. The ones that are not must never get `equivalent`. For `unknown`, a part of the reason. -/
def pairs : List (String × String) := [
  ("other-registers", "equivalent"), ("count-down", "equivalent"), ("bytes", "equivalent"),
  ("halfwords", "equivalent"), ("double-sum", "equivalent"), ("copy", "equivalent"),
  ("given-numbers", "equivalent"), ("absolute-sum", "equivalent"), ("test-at-the-end", "equivalent"),
  ("two-by-four", "equivalent"), ("copy-two", "equivalent"), ("absolute-two", "equivalent"),
  ("rare-word", "equivalent"), ("pointers-apart", "equivalent"), ("taken-away", "equivalent"),
  ("check-and-test-first", "equivalent"), ("check-backward", "equivalent"), ("check-two", "equivalent"),
  ("check-counts-sevens", "equivalent"), ("copy-positive", "equivalent"), ("copy-loads-first", "equivalent"),
  ("load-behind-store", "equivalent"), ("fill-by-bytes", "equivalent"), ("check-copy", "equivalent"),
  ("check-fill", "equivalent"), ("half-count", "equivalent"), ("quarter-count", "equivalent"),
  ("check-half-count", "equivalent"), ("halves-of-a-word", "equivalent"), ("byte-four-times", "equivalent"),
  ("one-more", "different"), ("first-left-out", "different"), ("move-before-load", "different"),
  ("only-zero", "different"), ("absolute-wrong-way", "different"), ("odd-length", "different"),
  ("second-word-twice", "different"), ("rare-word-counts", "different"), ("check-returns-one", "different"),
  ("check-first-left-out", "different"), ("copy-may-overlap", "different"), ("old-word", "different"),
  ("half-count-odd", "different"), ("halves-exchanged", "different"), ("shifted-by-eight", "different"),
  ("byte-twice", "different"), ("rare-half", "different"),
  ("check-left-out", "the loops are not in step"),
  ("one-loop-split", "could not match the loop at instruction 4 of the left code with the loops at instructions 5 and " ++
    "10 of the right code"),
  ("two-loops-joined", "could not match the loops at instructions 6 and 11 of the left code with the loop at " ++
    "instruction 5 of the right code"),
  ("blocks-of-four", "could not match the loop at instruction 2 of the left code with the loops at instructions 3 and " ++
    "15 of the right code"),
  ("from-both-ends", "with the loop at instruction 4 of the right code.\nLoops in step: what test runs show about the " ++
    "start of each step does not say that a0 is the same at the end.")]

/-- The claim of a pair. -/
def pairClaim (name : String) : IO Claim := do
  match (← ClaimFile.loadAny s!"Tests/data/loops-in-step/{name}/claim.json").claim with
  | .rv32 c => return c
  | _ => throw <| IO.userError s!"{name} is not a RISC-V claim"

/--
What `compare` answers for a pair, in one word, and the proof's verdict if there is one. The limit is far more than a
proof needs, because all pairs and other groups run at the same time, perhaps on a computer with few processors.
-/
def answer (dir : FilePath) (c : Claim) : IO String := do
  match ← Matchmark.Prove.proposeRv c dir 900 with
  | .equivalent file => return Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge c .equivalent file)
  | .different _ file =>
    return "different, " ++ Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge c .different file)
  | .none reason => return s!"unknown: {reason}"
  | _ => return "other"

/-- The pairs: equal ones get a proof that the judge accepts, the others never do. -/
def pairsSuite : Suite where
  name := "loops in step, pairs"
  run _ := IO.FS.withTempDir fun dir => do
    let one (name expected : String) : IO Result := do
      let c ← pairClaim name
      if (← IO.getEnv "MATCHMARK_SHOW").isSome then
        if let .ok (left, right) := shapes c then
          if let (.ok st, some start) := (Statement.find c left.loop right.loop, MemoryDifferent.allowed c) then
            let d := (st.draft c start left right).draft
            IO.eprintln s!"{name}: {repr st}\n{d.lemmas}\n{d.proof}"
      let got ← answer (dir / name) c
      let ok := match expected with
        | "equivalent" => got.startsWith "accepted: [Lean default, "
        | "different" => got.startsWith "different, accepted: [Lean default, "
        | reason => got.startsWith "unknown: " && got.contains reason
      return check s!"{name}: {got}" ok
    Samples.sideBySide <| pairs.map fun (name, expected) => one name expected

/-- A sum whose loop tests at its end, entered by a jump to that test. -/
def testsAtTheEnd : List Encoded := [0x00000613#32, 0x00000693#32, 0x0140006f#32, 0x00052783#32, 0x00f60633#32,
  0x00450513#32, 0x00168693#32, 0xfeb6e8e3#32, 0x00060513#32, 0x00008067#32]

/-- A sum of absolute values: a branch inside the loop skips the negation. -/
def absoluteSum : List Encoded := [0x00000613#32, 0x02058063#32, 0x00052783#32, 0x0007d463#32, 0x40f007b3#32,
  0x00f60633#32, 0x00450513#32, 0xfff58593#32, 0xfe5ff06f#32, 0x00060513#32, 0x00008067#32]

/-- Why code is not covered, or `covered`. -/
def notCovered (code : List Encoded) : String :=
  match Shape.of code with
  | .ok _ => "covered"
  | .error reason => reason

def suite : Suite where
  name := "loops in step"
  run _ := IO.FS.withTempDir fun dir => do
    let accepted := "accepted: [Lean default, "
    let c := Tests.Loops.inStep
    let (left, right) ← IO.ofExcept (shapes c)
    let some start := MemoryDifferent.allowed c | throw <| IO.userError "no input counts"
    let given ← judged (dir / "given") c (handStatement.draft c start left right).draft
    let found ← IO.ofExcept (Statement.find c left.loop right.loop)
    if (← IO.getEnv "MATCHMARK_SHOW").isSome then
      IO.eprintln (repr found)
      let d := (found.draft c start left right).draft
      IO.eprintln (d.lemmas ++ "\n" ++ d.proof)
    let searched ← judged (dir / "found") c (found.draft c start left right).draft
    let narrow := { c with assume := .signed 11#5 16 :: c.assume }
    let again ← IO.ofExcept (Statement.find narrow left.loop right.loop)
    let narrowed ← judged (dir / "narrow") narrow (again.draft narrow start left right).draft
    return .all [
      check s!"the proof with a count of 16 signed bits: {narrowed}" (narrowed.startsWith accepted),
      check s!"loop starts: {left.head}, {right.head}" (left.head == 2 && right.head == 3),
      check "code without a loop" (notCovered [0x00000613#32, 0x00008067#32] == "it has no loop"),
      check "a jump to the test at the end of the loop"
        (notCovered testsAtTheEnd == "the code before the loop has a branch or a jump"),
      check "a branch inside the loop" (notCovered absoluteSum == "a branch inside the loop stays in it"),
      check "the start of a loop entered at its test" ((Loop.of testsAtTheEnd).toOption.map (·.head) == some 7),
      check "the instructions of a round with a branch"
        ((Loop.of absoluteSum).toOption.map (·.round.mergeSort) == some [1, 2, 3, 4, 5, 6, 7, 8]),
      -- `li a2, 1`, `addi a2, a2, -1`, `bnez a2, -4`, and the last two again
      check "two loops" (match Loop.of [0x00100613#32, 0xfff60613#32, 0xfe061ee3#32, 0xfff60613#32, 0xfe061ee3#32,
          0x00008067#32] with
        | .error e => e == "it has more than one loop"
        | .ok _ => false),
      check "where loops start: none, one, one entered at its test, and one inside another"
        -- `li a2, 3`, `mv a3, a2`, `addi a3, a3, -1`, `bnez a3, -4`, `addi a2, a2, -1`, `bnez a2, -16`, `ret`
        (loopStarts [0x00000613#32, 0x00008067#32] == [] && loopStarts absoluteSum == [1] &&
          loopStarts testsAtTheEnd == [7] && loopStarts [0x00300613#32, 0x00060693#32, 0xfff68693#32, 0xfe069ee3#32,
            0xfff60613#32, 0xfe0618e3#32, 0x00008067#32] == [1, 2]),
      check "the side that is not covered is named"
        (match shapes { c with right := testsAtTheEnd } with
         | .error e => e == "the right code is not covered: the code before the loop has a branch or a jump"
         | .ok _ => false),
      check s!"the statement found has the parts of the one given: {repr found}"
        (found.rounds == handStatement.rounds && handStatement.facts.all (found.facts.contains ·)),
      check s!"the proof from the given statement: {given}" (given.startsWith accepted),
      check s!"the proof from the statement found: {searched}" (searched.startsWith accepted)]

end Tests.InStep
