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

/-- The proofs the judge has to accept: a name, and what the judge says. -/
def proofs (dir : FilePath) : List (String × IO String) :=
  [("registers only, the statement given", do
      judged (dir / "given") (← Tests.InStep.pairClaim "registers-only") registersOnly { left := 2, right := 2 }),
    ("in step, the statement found", found (dir / "in-step") Tests.Loops.inStep),
    ("forward and backward, the statement found", found (dir / "forward-backward") Tests.Loops.forwardBackward)] ++
  loadPairs.map fun name => (s!"{name}, the statement found", do found (dir / name) (← Tests.InStep.pairClaim name))

/--
Proofs that must not come about, with what stops each. The claims and statements are those of `registers-only` and
`other-registers` with one thing changed.
-/
def refused (dir : FilePath) : IO (List (String × String × IO String)) := do
  let c ← Tests.InStep.pairClaim "registers-only"
  let given := registersOnly
  let mayFail (part : String) := s!"the SAT solver found that the statement may not hold for the {part}"
  let from' (name why : String) (c : Claim) (st : Statement) := (name, why, judged (dir / name) c st { left := 2, right := 2 })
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
    check "four words against two" (found { c with left := c.right, right := c.left } |>.toOption |> (· == some (1, 2, 2))),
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
    let refused ← (← refused dir).mapM fun (name, why, says) => do
      let got ← says
      return check s!"{name}: {got}" (got == s!"no proof: {why}")
    return .all (accepted :: refused ++ (← dropped dir) ++ (← steps))

end Tests.Rounds
