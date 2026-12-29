/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Rounds
import Matchmark.Trusted.Judge
import Tests.InStep

/-!
Loops in step proved by the SAT solver: the start, a round and the finish are each a problem, and the judge has to
accept the proof from their contradictions.
-/

namespace Tests.Rounds

open Matchmark Matchmark.RV32 Matchmark.Prove Matchmark.Prove.InStep
open System (FilePath)

/-- The statement for `registers-only`: `t1` and `a6` count the rounds, and the sums in `t0` and `a7` are the same. -/
def registersOnly : Statement where
  rounds := 11#5
  facts := [.linear false 6#5 { perRound := 1#32 }, .linear true 16#5 { perRound := 1#32 }, .same 5#5 17#5]
  sameMemory := false
  leftWritten := [5#5, 6#5]
  rightWritten := [16#5, 17#5]

/-- What the judge says about the solver's proof from a statement. -/
def judged (dir : FilePath) (c : Claim) (st : Statement) (at' : Rounds.Meeting) : IO String := do
  let some start := MemoryDifferent.allowed c | return "no input counts"
  let w ← Workshop.setUp dir c
  match ← Rounds.proveWith w st at' start 300 with
  | .error e => return s!"no proof: {e}"
  | .ok file => return Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge c .equivalent file)

/-- What the judge says about the solver's proof from the statement the search finds. -/
def found (dir : FilePath) (c : Claim) : IO String := do
  let (left, right) ← match loops c with
    | .ok s => pure s
    | .error e => return s!"not covered: {e}"
  match Statement.find c left right with
  | .error e => return s!"no statement: {e}"
  | .ok st => judged dir c st (.of st left right)

/-- Pairs with loads and without stores, which the solver proves from the statement found. -/
def loadPairs : List String := ["other-registers", "count-down", "bytes", "halfwords", "double-sum", "given-numbers",
  "two-by-four", "pointers-apart", "taken-away"]

/-- Pairs with stores, which the solver proves from the statement found. -/
def storePairs : List String := ["copy", "copy-two", "copy-positive", "copy-loads-first", "load-behind-store",
  "fill-by-bytes"]

/-- The proofs the judge has to accept: a name, and what the judge says. -/
def proofs (dir : FilePath) : List (String × IO String) :=
  [("registers only, the statement given", do
      judged (dir / "given") (← Tests.InStep.pairClaim "registers-only") registersOnly { left := 2, right := 2 }),
    ("in step, the statement found", found (dir / "in-step") Tests.Loops.inStep),
    ("forward and backward, the statement found", found (dir / "forward-backward") Tests.Loops.forwardBackward)] ++
  (loadPairs ++ storePairs).map fun name =>
    (s!"{name}, the statement found", do found (dir / name) (← Tests.InStep.pairClaim name))

/--
Proofs that must not come about, with what stops each. The claims and statements are those of `registers-only` and
`other-registers` with one thing changed.
-/
def refused (dir : FilePath) : IO (List (String × String × IO String)) := do
  let c ← Tests.InStep.pairClaim "registers-only"
  let given := registersOnly
  let mayFail (part : String) := s!"the SAT solver found that the statement may not hold for the {part}"
  let from' (name why : String) (c : Claim) (st : Statement) :=
    (name, why, judged (dir / name) c st { left := 2, right := 2 })
  let loads ← Tests.InStep.pairClaim "other-registers"
  let (left, right) ← IO.ofExcept (loops loads)
  let st ← IO.ofExcept (Statement.find loads left right)
  let steps ← Tests.InStep.pairClaim "two-by-four"
  let (one, more) ← IO.ofExcept (loops steps)
  let two ← IO.ofExcept (Statement.find steps one more)
  let inSteps (name why : String) (c : Claim) (st : Statement) :=
    (name, why, judged (dir / name) c st (.of st one more))
  let sums := Tests.Loops.forwardBackward
  let (forward, backward) ← IO.ofExcept (loops sums)
  let ends ← IO.ofExcept (Statement.find sums forward backward)
  let fromEnds (name why : String) (c : Claim) (st : Statement) :=
    (name, why, judged (dir / name) c st (.of st forward backward))
  let turned (right : Bool) : Statement := { ends with facts := ends.facts.map fun
    | .linear side reg v =>
      .linear side reg (if side = right then { v with forward := v.backward, backward := v.forward } else v)
    | f => f }
  return [
    fromEnds "backward, one word too far" (mayFail "round") Tests.Loops.readsTooFar ends,
    fromEnds "words from the second one on" (mayFail "round") sums
      { ends with words := ends.words.map fun first => { first with constant := 4#32 } },
    fromEnds "a sum without its first word" (mayFail "round") sums { ends with words := none },
    fromEnds "the forward loop has the last words" (mayFail "round") sums (turned false),
    fromEnds "the backward loop has the first words" (mayFail "round") sums (turned true),
    fromEnds "the backward loop takes words away" (mayFail "round")
      { sums with right := sums.right.set 6 (.word 0x40f60633#32) } ends,
    inSteps "a length that may be odd" (mayFail "round")
      { steps with assume := steps.assume.filter fun | .multipleOf r _ => r ≠ 11#5 | _ => true } two,
    inSteps "steps of one word and four" (mayFail "round") steps { two with leftRounds := 1 },
    inSteps "steps of four words and eight" (mayFail "round") steps { two with leftRounds := 4, rightRounds := 2 },
    inSteps "steps of two words" (mayFail "round") steps { two with shift := 1 },
    inSteps "steps of eight words, which the claim does not say" (mayFail "finish") steps { two with shift := 3 },
    from' "the counter starts at 1" (mayFail "start") c
      { given with facts := .linear false 6#5 { constant := 1#32, perRound := 1#32 } :: given.facts.drop 1 },
    from' "the counter goes up by 2" (mayFail "round") c
      { given with facts := .linear false 6#5 { perRound := 2#32 } :: given.facts.drop 1 },
    from' "the sums have nothing to do with each other" (mayFail "finish") c { given with facts := given.facts.take 2 },
    -- `t1` holds the number of rounds, and nothing is said about it on the right
    from' "the claim compares t1" (mayFail "finish") { c with mayDiffer := c.mayDiffer.filter (· ≠ 6#5) } given,
    -- `mv a0, t1`
    from' "the left returns its counter" (mayFail "finish") { c with left := c.left.set 6 (.word 0x00030513#32) } given,
    -- `bltu a1, a6`: without rounds left `a6` and `a1` are one row, so this branch never leaves
    from' "the right goes round once more" "the finish has no clauses: a side does not get there"
      { c with right := c.right.set 2 (.word 0x0105e863#32) } given,
    -- `bltu t1, a1`
    from' "the left leaves while rounds are left" (mayFail "round")
      { c with left := c.left.set 2 (.word 0x00b36863#32) } given,
    ("a load outside the memory of the claim", mayFail "round",
      judged (dir / "outside") { loads with memory := loads.memory.map fun part => { part with size := 4 } } st
        (.of st left right))]

/--
Proofs that must not come about for loops behind a check, with what stops each. The statement and the places where the
sides meet are those of `check-and-test-first`, or of its left side against itself, with one thing changed.
-/
def refusedBehind (dir : FilePath) : IO (List (String × String × IO String)) := do
  let mayFail (part : String) := s!"the SAT solver found that the statement may not hold for the {part}"
  let disagree := "the SAT solver found that the sides may not agree if there is no step to do"
  let noReturn := "the run without a step has no clauses: a side does not get there"
  let found (c : Claim) : IO (Statement × Rounds.Meeting × Rounds.Behind) := do
    let (left, right) ← IO.ofExcept (loops c)
    let st ← IO.ofExcept (Statement.find c left right)
    let at' := Rounds.Meeting.of st left right
    let some behind := at'.behind | throw <| IO.userError "the sides meet with no step done"
    return (st, at', behind)
  let c ← Tests.InStep.pairClaim "check-and-test-first"
  let (st, at', behind) ← found c
  let twice := { c with right := c.left }
  let (own, ends, _) ← found twice
  let one (name why : String) (c : Claim) (st : Statement) (at' : Rounds.Meeting) :=
    (name, why, judged (dir / name) c st at')
  return [
    -- `li a0, 1` where there are no words
    one "1 for no words" disagree { twice with right := c.left.set 10 (.word 0x00100513#32) } own ends,
    -- `nop` in place of the check, so every run gets to the loop
    one "no check" noReturn { twice with right := c.left.set 0 (.word 0x00000013#32) } own ends,
    -- `beqz a0`
    one "a check of another register" disagree { twice with right := c.left.set 0 (.word 0x02050463#32) } own ends,
    -- `addi a5, a0, 4`
    one "the first word left out" (mayFail "start") { twice with right := c.left.set 2 (.word 0x00450793#32) } own ends,
    -- `li a0, 1` before the loop
    one "a sum from 1" (mayFail "start") { twice with right := c.left.set 4 (.word 0x00100513#32) } own ends,
    one "the right side one round behind" (mayFail "start") c st
      { at' with behind := some { behind with more := (behind.more.1, behind.more.2 - 1) } },
    one "the left side one round ahead" (mayFail "start") c st
      { at' with behind := some { behind with more := (behind.more.1 + 1, behind.more.2) } },
    one "a run without words is said not to return" noReturn c st
      { at' with behind := some { behind with leftBack := 10 } },
    one "no check in the proof" (mayFail "start") c st { at' with behind := none },
    one "any number of words" (mayFail "round")
      { c with assume := c.assume.filter fun | .below .. => false | _ => true } st at']

/--
Proofs that must not come about for loops that write memory, with what stops each. The claims and statements are those
of `copy`, `copy-two`, `copy-loads-first` and `load-behind-store` with one thing changed.
-/
def refusedStores (dir : FilePath) : IO (List (String × String × IO String)) := do
  let mayFail (part : String) := s!"the SAT solver found that the statement may not hold for the {part}"
  let changed (pair : String) : IO (Claim × ((name why : String) → Claim → (Statement → Statement) →
      String × String × IO String)) := do
    let c ← Tests.InStep.pairClaim pair
    let (left, right) ← IO.ofExcept (loops c)
    let st ← IO.ofExcept (Statement.find c left right)
    return (c, fun name why c change => (name, why, judged (dir / name) c (change st) (.of st left right)))
  let (copy, one) ← changed "copy"
  let (first, loads) ← changed "copy-loads-first"
  let (behind, sums) ← changed "load-behind-store"
  let right (c : Claim) (index : Nat) (word : Word) : Claim := { c with right := c.right.set index (.word word) }
  return [
    -- `sw a4, 0(a1)`
    one "another value stored" (mayFail "round") (right copy 4 0x00e5a023#32) id,
    -- `sw a6, 4(a1)`
    one "a store to another address" (mayFail "round") (right copy 4 0x0105a223#32) id,
    -- `nop`
    one "a store on one side" (mayFail "round") (right copy 4 0x00000013#32) id,
    -- `sh a6, 0(a1)`
    one "half of the word stored" (mayFail "round") (right copy 4 0x01059023#32) id,
    one "a store where the claim says read" (mayFail "round")
      { copy with memory := copy.memory.map fun part => { part with access := .read } } id,
    one "a store outside the memory of the claim" (mayFail "round")
      { copy with memory := copy.memory.map fun part => if part.access = .read then part else { part with size := 4 } }
      id,
    one "a statement about the memory of the input" "the round has no clauses: a side does not get there" copy
      ({ · with sameMemory := false }),
    loads "buffers that may overlap" (mayFail "round")
      { first with assume := first.assume.filter fun | .apart .. => false | _ => true } id,
    -- `add a5, a5, a6`
    sums "the old word in place of the one stored" (mayFail "round") (right behind 7 0x010787b3#32) id]

/-- Where the sides of loops behind a check meet, and what is found out about their rounds. -/
def behindCheck : IO (List Result) := do
  let c ← Tests.InStep.pairClaim "check-and-test-first"
  let (left, right) ← IO.ofExcept (loops c)
  let st ← IO.ofExcept (Statement.find c left right)
  let two ← Tests.InStep.pairClaim "check-two"
  let ahead := (do
    let (left, right) ← loops two
    return (← Statement.find two left right).ahead left right).toOption
  let (first, last) ← IO.ofExcept (loops (← Tests.InStep.pairClaim "two-by-four"))
  -- `beqz a1, 20`, `addi a1, a1, -1`, `blt a1, a2, -4`, `bnez a1, -8`, and `ret` twice
  let twoWays : List Encoded := [0x00058a63#32, 0xfff58593#32, 0xfec5cee3#32, 0xfe059ce3#32, 0x00008067#32,
    0x00008067#32]
  let zero (side : Bool) (reg : Reg) : Fact := .linear side reg {}
  return [
    check s!"behind a check, the sides meet at the end of a round: {left.head}"
      (left.head == 8 && left.back == some 8 && left.behind == some 1),
    check s!"a loop that every run gets to starts at its first instruction: {right.head}"
      (right.head == 2 && right.back == some 10 && right.behind == some 0),
    check "one step takes one more round on the right" (st.ahead left right == some (0, 1)),
    check "one step takes one more round on the left, of two" (ahead == some (some (1, 0))),
    check "two loops that every run gets to meet with no step done" (first.behind.isNone && last.behind.isNone),
    check "two ways back to the start behind a check"
      (match loops { c with left := twoWays } with
       | .error e => e == "the left code is not covered: the loop behind a check goes back to its start from more " ++
           "than one place"
       | .ok _ => false),
    check "values dropped on both sides may be equal"
      (pairsOf [zero false 10#5, .linear false 11#5 { constant := 1#32 }, zero true 12#5, zero true 10#5] ==
        [.same 10#5 10#5]),
    check "one register stands for one on the other side"
      (pairsOf [zero false 10#5, zero false 11#5, zero true 12#5] == [.same 10#5 12#5])]

/--
In `rare-word`, `a6` is 0 on the left until the loop comes across the word `0x12345000`. All test runs agree that it
stays 0. The solver names that word, and the statement without `a6` is proved.
-/
def dropped (dir : FilePath) : IO (List Result) := do
  let c ← Tests.InStep.pairClaim "rare-word"
  let (left, right) ← IO.ofExcept (loops c)
  let st ← IO.ofExcept (Statement.find c left right)
  let some start := MemoryDifferent.allowed c | throw <| IO.userError "no input counts"
  let (proof, tried) ← Rounds.refine (← Workshop.setUp (dir / "rare") c) st left right start 300
  let says ← match proof with
    | .error e => pure s!"no proof: {e}"
    | .ok file => pure (Tests.Judge.describe (.ok <| ← Matchmark.Judge.judge c .equivalent file))
  let zero : Fact := .linear false 16#5 {}
  -- a step from a state with this word, as the solver names it
  let word : State := ⟨fun i => if i = 10#5 then 0x1000#32 else if i = 11#5 then 2#32 else 0#32,
    fun a => if a = 0x1001#32 then 0x50#8 else if a = 0x1002#32 then 0x34#8 else if a = 0x1003#32 then 0x12#8 else 0#8⟩
  let trial : Trial := ⟨word, some (fun _ => 0#32, word.regs, word.regs)⟩
  let kept := (st.prune c left right [trial]).toOption.map (·.facts)
  return [
    check s!"the proof without a part that is false for one word: {says}" (says.startsWith "accepted: [Lean default, "),
    check "test runs agree that a6 stays 0" (st.facts.contains zero),
    check s!"the solver's input drops only that: {repr (tried.map (·.facts))}"
      (tried.map (·.facts) == [st.facts, st.facts.filter (· ≠ zero)]),
    check s!"a step that comes across the word drops it: {repr kept}" (kept == some (st.facts.filter (· ≠ zero)))]

/-- How many rounds go in a step, and what the number of steps needs in the conditions. -/
def steps : IO (List Result) := do
  let c ← Tests.InStep.pairClaim "two-by-four"
  let found (c : Claim) := do
    let (left, right) ← loops c
    let st ← Statement.find c left right
    return (st.leftRounds, st.rightRounds, st.shift)
  let words (c : Claim) := (do
    let (left, right) ← loops c
    return (← Statement.find c left right).words.isSome).toOption
  let says (counts : List (Nat × Nat)) := match ratio counts with
    | .ok (a, b) => s!"{a} to {b}"
    | .error e => e
  let odd : Claim := { c with assume := c.assume.filter fun | .multipleOf r _ => r ≠ 11#5 | _ => true }
  let st : Statement := { registersOnly with rounds := 11#5 }
  return [
    check "two words against four" (found c |>.toOption |> (· == some (2, 1, 2))),
    check "four words against two"
      (found { c with left := c.right, right := c.left } |>.toOption |> (· == some (1, 2, 2))),
    check "no statement without the condition on the length" (found odd |>.toOption |> (·.isNone)),
    check "two to one" (says [(0, 0), (4, 2), (2, 1)] == "2 to 1"),
    check "two to three" (says [(4, 6), (2, 3)] == "2 to 3"),
    check "one run apart" (says [(4, 2), (2, 2)] == "the loops are not in step: in a test run they went 2 and 2 rounds"),
    check "too many rounds" (says [(17, 1)] == "the loops are not in step: in a test run they went 17 and 1 rounds"),
    check "no rounds on one side" (says [(4, 0)] == "the loops are not in step: in a test run they went 4 and 0 rounds"),
    check "no sums of words where the registers say enough" (words c == some false),
    check "sums of words where no register is equal" (words Tests.Loops.forwardBackward == some true),
    check "no rounds" (says [(0, 0)] == "no test run went round twice"),
    check "a multiple of 4 counts steps of 4" ({ st with shift := 2 }.whole [.multipleOf 11#5 4]),
    check "a multiple of 4 counts steps of 2" ({ st with shift := 1 }.whole [.multipleOf 11#5 4]),
    check "a multiple of 4 does not count steps of 8" (!{ st with shift := 3 }.whole [.multipleOf 11#5 4]),
    check "another register" (!{ st with shift := 1 }.whole [.multipleOf 10#5 4]),
    check "a shift by 32" (!{ st with shift := 32 }.whole [.multipleOf 11#5 (2 ^ 32)]),
    check "steps of one round need no condition" (st.whole [])]

def suite : Suite where
  name := "rounds from the solver"
  run _ := IO.FS.withTempDir fun dir => do
    let accepted ← Samples.sideBySide <| (proofs dir).map fun (name, says) => do
      let got ← says
      return check s!"{name}: {got}" (got.startsWith "accepted: [Lean default, ")
    let one : String × String × IO String → IO Result := fun (name, why, says) => do
      let got ← says
      return check s!"{name}: {got}" (got == s!"no proof: {why}")
    let refused ← (← refused dir).mapM one
    let behind ← (← refusedBehind dir).mapM one
    let stores ← (← refusedStores dir).mapM one
    return .all (accepted :: refused ++ behind ++ stores ++ (← dropped dir) ++ (← steps) ++ (← behindCheck))

end Tests.Rounds
