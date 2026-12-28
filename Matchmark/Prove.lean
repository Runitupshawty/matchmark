/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.ArmDifferent
import Matchmark.Prove.ArmEquivalent
import Matchmark.Prove.Equivalent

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
  | equivalent (exported : FilePath)
  /-- with an input on which the two pieces of code disagree -/
  | different (input : Input) (exported : FilePath)
  | armDifferent (input : ArmDifferent.Input) (exported : FilePath)
  /-- no proof, and why -/
  | none (reason : String)

/-- A cell in a part that may differ, and another part that may have the cell too and has to be the same. -/
private def unclear (claim : Claim) (cells : List Sat.Cell) : Option (Sat.Cell × Part) :=
  cells.findSome? fun cell =>
    if claim.memory.any fun part => part.access == .scratch && cell.inside claim.assume part then
      (claim.memory.find? fun part => part.access != .scratch && !cell.outside claim.assume part &&
        (Sat.Cell.of claim.assume part.reg part.offset).reg != cell.reg).map (cell, ·)
    else none

/-- Why there is no verdict, although a SAT solver has named an input: these registers and cells of memory. -/
private def refutedText (claim : Claim) (input : Input) (memory : List (Sat.Cell × RV32.Word)) : String :=
  match claim.assume.find? fun c => !decide (c.Holds input.regs) with
  | some broken =>
    s!"The claim is about {Show.inputs { claim with assume := [broken] }}. A proof uses this condition only " ++
      "to tell which loads and stores cannot reach the same bytes, and the search for one ended with an input " ++
      s!"that breaks it: {Show.input input}."
  | none =>
    if memory.isEmpty then
      s!"With {Show.input input}, the results differ, but that does not count, because a return " ++
        "address is not a multiple of four."
    else
      let cells := (memory.filter fun (_, value) => value ≠ 0#32).map fun (cell, value) =>
        s!"0x{value.toHex} at {cell.text}"
      s!"The search for a proof ended with an input for which the results may differ: {Show.input input}, and " ++
        (if cells.isEmpty then "only zeros in memory" else ", ".intercalate cells) ++
        ". Matchmark does not run code with such an input." ++
        match unclear claim (memory.map (·.1)) with
        | some (cell, part) =>
          s!" The four bytes at {cell.text} have to be the same at the end, because no condition says that " ++
            s!"they are apart from the {Show.part part}."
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
      return .none s!"The results differ for {repr input}, but the proof failed: {messages}"
  -- most differences show up at once
  let first ← Different.find claim (min 1000 (← left))
  if let some input := first.input then return ← different input
  -- if some input takes too many steps, there cannot be a proof, and the reason names that input
  let inputs := first.lateInput.toList ++ first.longest
  let reason ← match ← Equivalent.prove workshop ((← left) / 1000) inputs with
    | .proved exported => return .equivalent exported
    | .refuted input memory =>
      if let some input := Different.simplify claim input then return ← different input
      pure (refutedText claim input memory)
    | .failed reason => pure reason
  let trials := first.or (← Different.find claim (min 10000 (← left)))
  if let some input := trials.input then return ← different input
  return .none s!"{trials.text} There is no proof that the results are always the same.\n{reason}"

/-- The same for Arm code. -/
def proposeArm (claim : Armv6M.Claim) (dir : FilePath) (seconds : Nat) : IO Proposal := do
  if let some reason := ArmDifferent.obstacle claim then return .none reason
  let some start := ArmDifferent.meeting claim.assume | return .none "No input meets the conditions."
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
  let reason ← match ← ArmEquivalent.prove workshop claim start ((← left) / 1000) with
    | .proved exported => return .equivalent exported
    | .refuted v =>
      if let some v := ArmDifferent.simplify claim v then return ← different v
      pure "A SAT solver named an input, but it shows no difference."
    | .failed reason => pure reason
  let trials := first.or (← ArmDifferent.find claim (min 10000 (← left)))
  if let some v := trials.input then return ← different v
  return .none <| s!"In {trials.same} trial runs both sides gave the same results. " ++
    s!"There is no proof that they always do.\n{reason}"

def propose (claim : Challenge.AnyClaim) (dir : FilePath) (seconds : Nat) : IO Proposal :=
  match claim with
  | .rv32 c => proposeRv c dir seconds
  | .armv6m c => proposeArm c dir seconds

end Matchmark.Prove
