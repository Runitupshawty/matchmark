/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.ArmDifferent
import Matchmark.Prove.CallDifferent
import Matchmark.Prove.CallEquivalent
import Matchmark.Prove.ArmEquivalent
import Matchmark.Prove.Equivalent
import Matchmark.Prove.Obstacle
import Matchmark.Prove.Rounds
import Matchmark.Prove.Little

/-!
# Looking for a proof

Nothing here is trusted. This code may guess, call solvers and be wrong: whatever it proposes is
judged afterwards, and a bad proposal can only turn into `unknown`.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open System (FilePath)

/-- What the search came up with for a claim. A proof is a file made by `Workshop.try`. -/
inductive Proposal
  /-- with what trial runs got to, if some were made -/
  | equivalent (exported : FilePath) (reached : Option Search.Reached := none)
  /-- with an input on which the two pieces of code disagree -/
  | different (input : Input) (exported : FilePath)
  | armDifferent (input : ArmDifferent.Input) (exported : FilePath)
  /-- for a claim with calls, with lines that say what the inputs and answers of the proof show -/
  | callsDifferent (shown : List String) (exported : FilePath)
  /-- no proof, and why -/
  | none (reason : String)

/-- A cell in a part that may differ, and another part that may have the cell too and has to be the same. -/
def unclear (claim : Claim) (cells : List Sat.Cell) : Option (Sat.Cell × Part) :=
  cells.findSome? fun cell =>
    if claim.memory.any fun part => part.access == .scratch && cell.inside claim.assume part cell.size then
      (claim.memory.find? fun part => part.access != .scratch && !cell.outside claim.assume part &&
        (Sat.firstByte claim.assume part).reg != cell.reg).map (cell, ·)
    else none

/-- Why there is no verdict, although a SAT solver has named this input for a proof with these cells. -/
private def refutedText (claim : Claim) (input : Input) (cells : List Sat.Cell) : String :=
  match claim.assume.find? fun c => !decide (c.Holds input.regs) with
  | some broken =>
    s!"The claim is about {Show.inputs { claim with assume := [broken] }}. A proof uses this condition only " ++
      "to tell which loads and stores cannot reach the same bytes, and the search for one ended with an input " ++
      s!"that breaks it: {Show.input claim input}."
  | none =>
    if !claim.known.isEmpty then
      "A proof uses the numbers that the claim gives for memory only where it gives all bytes that one load " ++
        "reads, and the search for one ended with an input for which the results may differ if memory holds " ++
        s!"other numbers: " ++
        s!"{Show.input { claim with known := [] } input}. With " ++
        "the given numbers, a run shows no difference."
    else if cells.isEmpty then
      s!"With {Show.input claim input}, the results differ, but that does not count, because a return " ++
        "address is not a multiple of four."
    else
      s!"The search for a proof ended with an input for which it cannot tell whether the results differ: " ++
        s!"{Show.input claim input}. A run with it shows no difference." ++
        match unclear claim cells with
        | some (cell, part) =>
          let (bytes, have', they) :=
            if cell.word then ("four bytes", "have", "they are") else ("byte", "has", "it is")
          s!" The {bytes} at {cell.text} {have'} to be the same at the end, because no condition says that " ++
            s!"{they} apart from the {Show.part part}."
        | none => ""

/--
Looks for a proof of either verdict for about `seconds` at most, using the empty folder `dir` for
its work.
-/
def proposeRv (claim : Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
  if let some reason := obstacle claim then return .none reason
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return deadline - (← IO.monoMsNow)
  let workshop ← Workshop.setUp dir claim
  let different (input : Input) : IO Proposal := do
    match ← Different.prove workshop input (max 10 ((← left) / 1000)) with
    | .ok exported => return .different input exported
    | .error messages =>
      return .none s!"With {Show.input claim input}, the results differ, but the proof failed: {messages}"
  -- most differences show up at once
  let first ← Different.find claim (min 1000 (← left))
  if let some input := first.input then return ← different input
  -- if a side takes too many steps or uses other memory, there cannot be a proof, and the reason names that input
  let inputs := first.lateInput.toList ++ first.outsideInput.toList ++ first.longest
  let reason ← match ← Equivalent.prove workshop ((← left) / 1000) inputs with
    | .proved exported => return .equivalent exported (some first.reached)
    | .different input => return ← different input
    | .refuted input cells => pure (refutedText claim input cells)
    | .failed reason => pure reason
  let trials := first.or (← Different.find claim (min 10000 (← left)))
  if let some input := trials.input then return ← different input
  -- loops that run too long for the search above may still go round in step
  let mut reason := reason
  if trials.late > 0 && trials.outside = 0 then
    match ← Rounds.search workshop ((← left) / 1000) with
    | .proved exported => return .equivalent exported
    | other => reason := s!"{reason}\n{Rounds.reasonText claim other}"
  return .none s!"{Different.text trials} There is no proof that the results are always the same.\n{reason}"

/-- The same for Arm code. -/
def proposeArm (claim : Armv6M.Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
  if let some reason := ArmDifferent.obstacle claim then return .none reason
  let some start := ArmDifferent.startOf claim
    | return .none "No input meets the conditions."
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return deadline - (← IO.monoMsNow)
  let workshop ← Workshop.setUpArm dir claim
  let different (v : ArmDifferent.Values) : IO Proposal := do
    match ← ArmDifferent.prove workshop claim v (max 10 ((← left) / 1000)) with
    | .ok exported => return .armDifferent (ArmDifferent.input v) exported
    | .error reason => return .none s!"An input showed a difference, but the proof failed: {reason}"
  -- most differences show up at once
  let first ← ArmDifferent.find claim (min 1000 (← left))
  if let some v := first.input then return ← different v
  -- if a side takes too many steps, there cannot be a proof, and the reason names that input
  let inputs := first.lateInput.toList ++ first.longest
  let reason ← match ← ArmEquivalent.prove workshop claim start ((← left) / 1000) inputs with
    | .proved exported => return .equivalent exported (some first.reached)
    | .refuted v =>
      if let some v := ArmDifferent.simplify claim v then return ← different v
      pure "A SAT solver named an input, but it shows no difference."
    | .failed reason => pure reason
  let trials := first.or (← ArmDifferent.find claim (min 10000 (← left)))
  if let some v := trials.input then return ← different v
  return .none <| s!"{ArmDifferent.text trials} There is no proof that the results are always the same.\n{reason}"

/--
The same for code with calls. A few trial runs come first, because they find most differences at once. Then comes the
search for a proof that both sides do the same, and the time that is left goes to more trial runs.
-/
def proposeCalls (claim : Calls.Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
  if let .error (.contradiction conditions) := Input.meeting claim.function.assume then
    return .none (NoInput.contradiction conditions).text
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return deadline - (← IO.monoMsNow)
  -- half of the time that is left, and enough for short runs if there is none
  let toSimplify : IO Nat := return max 1000 ((← left) / 2)
  let workshop ← Workshop.setUpCalls dir claim
  let different (e : CallDifferent.Example) : IO Proposal := do
    let e ← CallDifferent.simplify claim e (← toSimplify)
    match ← CallDifferent.prove workshop claim e (max 10 ((← left) / 1000)) with
    | .ok exported => return .callsDifferent (e.lines claim) exported
    | .error messages => return .none s!"{e.inputText claim} shows a difference, but the proof failed: {messages}"
  let first ← CallDifferent.find claim ((← left) / 4) (trials := 100)
  if let some e := first.shown then return ← different e
  let reason ← match ← CallEquivalent.prove workshop claim ((← left) * 2 / 3000) with
    | .proved exported => return .equivalent exported
    | .different e => return ← different e
    | .failed reason => pure reason
  let found ← CallDifferent.find claim ((← left) / 2)
  if let some e := found.shown then return ← different e
  if found.tried = 0 then
    return .none ("The search found no input that meets the conditions on the compared function, so there were no " ++
      "trial runs.")
  let tried := s!"In {found.tried} trial runs with made-up answers of the called functions, "
  match found.perhaps with
  | some (e, d) =>
    -- a run that does not end shows nothing, and the search for a proof knows the loop
    if d.place == .unfinished then return .none (tried ++ s!"no difference that counts showed up.\n{reason}")
    let (e, d) ← CallDifferent.simplifyPerhaps claim e d (← toSimplify)
    return .none (tried ++ "no difference that counts showed up.\n" ++ CallDifferent.perhapsText claim e d)
  | none =>
    return .none (tried ++ s!"both sides did the same. There is no proof that they always do.\n{reason}")

/-- What the trial runs before an `equivalent` got to, if the search made some. -/
def Proposal.reached : Proposal → Option Search.Reached
  | .equivalent _ reached => reached
  | _ => Option.none

def propose (claim : Challenge.AnyClaim) (dir : FilePath) (seconds : Nat) : IO Proposal :=
  match claim with
  | .rv32 c => proposeRv c dir seconds
  | .armv6m c => proposeArm c dir seconds
  | .calls c => proposeCalls c dir seconds

end Matchmark.Prove
