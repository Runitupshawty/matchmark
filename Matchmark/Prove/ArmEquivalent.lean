/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.ArmDifferent
import Matchmark.Prove.Sat.ArmCheck
import Matchmark.Prove.Sat.Plan
import Matchmark.Prove.Sat.Solve

/-!
# Looking for a proof that two pieces of Arm code do the same

Each side gets an image, RISC-V code that does the same, and the search follows both images as it follows RISC-V
code. The claim turns into clauses about single bits, and the same SAT solver looks for a contradiction. If there is
one, its steps make a proof for Lean's kernel. If there is none, the solver names an input: one that needs more
rounds of a loop, or one that shows a difference.
-/

set_option autoImplicit false

namespace Matchmark.Prove.ArmEquivalent

open ArmDifferent (Values)
open System (FilePath)

/-- How the search ended. -/
inductive Outcome
  | proved (exported : FilePath)
  /-- a SAT solver found an input that may show a difference -/
  | refuted (input : Values)
  | failed (reason : String)

/-- A proof from the SAT solver's steps, which are in the file `steps.txt`. -/
private def draft (start : Values) (plans : Sat.Plans) (families : Nat) : Draft :=
  let room := Sat.depthFor families
  { verdict := .equivalent
    imports := ["Matchmark.Prove.ArmRun", "Matchmark.Prove.Sat.ArmCheck", "Matchmark.Prove.Sat.Load"]
    lemmas :=
s!"load_steps last (Matchmark.Prove.Sat.Arm.problem claim {plans.left.source} {plans.right.source}) {room}
  \"steps.txt\"

set_option maxHeartbeats 0\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.Arm.equivalent_of_derived claim ({(ArmDifferent.input start).source})
    (by decide +kernel) {plans.left.source} {plans.right.source} {room} last (by decide +kernel)" }

/-- The input that the solver found, from the rows for the registers and those for the flags. -/
private def fromRows (rows : List RV32.Word) : Values :=
  let row (i : RV32.Reg) := rows.getD i.toNat 0#32
  let flags := [Armv6M.Flag.n, .z, .c, .v].map fun f =>
    if (row (Sat.Arm.flagPlace f)).getLsbD (Sat.Arm.flagBit f) then 1#32 else 0#32
  ((List.finRange 15).map (fun i => row (Sat.Arm.place i)) ++ flags).toArray

/-- The two images as a claim for the search for plans, which needs only the code and the limits on registers. -/
def imageClaim (c : Armv6M.Claim) : Option Claim := do
  let left ← ArmImage.image c.left c.align c.compareFlags
  let right ← ArmImage.image c.right c.align c.compareFlags
  return { left := left.code, right := right.code, assume := Sat.Arm.limits c.assume, mayDiffer := [] }

/-- An input for the images. -/
def imageInput (v : Values) : Input :=
  let regs := Sat.Arm.registers (ArmDifferent.state v)
  { registers := (List.range 32).filterMap fun i =>
      let value := regs (.ofNat 5 i)
      if value = 0#32 then none else some (.ofNat 5 i, value) }

/-- An input for people. -/
private def inputText (v : Values) : String :=
  let (regs, flags) := ArmDifferent.input v
  let set := [Armv6M.Flag.n, .z, .c, .v].filter (·.read flags)
  ", ".intercalate ((regs.map fun (r, w) => s!"{ClaimFile.armRegName r} = 0x{w.toHex}") ++
    (set.map fun f => s!"flag {ClaimFile.armFlagName f} = 1") ++ ["all other registers and flags 0"])

/-- How a run of one side ends. -/
private inductive Ending
  | returned (steps : Nat)
  /-- at an instruction that the model does not cover, or that leads out of the code -/
  | stopped (index : Nat)
  | late

private def ending (c : Armv6M.Claim) (code : List (BitVec 16)) (v : Values) : Ending := Id.run do
  let mut s := ArmDifferent.state v
  let mut index := 0
  for steps in [:ArmDifferent.stepLimit c] do
    match Armv6M.step code c.align index s with
    | none => return .stopped index
    | some (.exit _) => return .returned steps
    | some (.at next after) =>
      let regs := Array.ofFn after.regs
      s := { after with regs := fun r => regs[r.val]! }
      index := next
  return .late

/-- Why the images cannot be followed with these inputs. `reason` is what the search for plans says. -/
private def obstacle (c : Armv6M.Claim) (inputs : List Values) (reason : String) : String := Id.run do
  let sides := [("left", c.left), ("right", c.right)]
  let mut longest : Option (Nat × Values × String) := none
  for (side, code) in sides do
    for v in inputs do
      match ending c code v with
      | .stopped index =>
        let word := code.getD index 0
        let covered := (Armv6M.decode word).isSome && index < code.length
        return s!"With {inputText v}, the {side} code gets to instruction {index + 1}, {word.toHex}, " ++
          if covered then s!"`{Show.armWord word}`, and cannot go on there." else "which the model does not cover."
      | .late =>
        return s!"With {inputText v}, the {side} code does not return within {ArmDifferent.stepLimit c} steps, " ++
          "and a proof has to follow every step."
      | .returned steps => if longest.all (·.1 < steps) then longest := some (steps, v, side)
  let some (steps, v, side) := longest | return reason
  return s!"With {inputText v}, the {side} code takes {steps} steps. A proof has to follow every step on every way " ++
    "through the code, and those are too many."

/-- Which bits are known besides the conditions when the solver looks for an input. -/
private inductive Known
  /-- none, as in a proof -/
  | conditions
  /-- also that both sides return through a register with an odd number -/
  | odd
  /-- also that `sp` is a multiple of four -/
  | aligned

/-- The conditions for returns, for the registers through which the code returns. -/
private def returnText (c : Armv6M.Claim) : String :=
  let registers := (ArmDifferent.returnRegisters c.left ++ ArmDifferent.returnRegisters c.right).eraseDups
  match registers.map ClaimFile.armRegName with
  | [r] => s!"Code returns with `bx {r}` only if the lowest bit of `{r}` is one, and no condition says so"
  | _ => "Code returns with `bx` only if the lowest bit of the register is one, and no condition says so"

/--
Looks for a proof for about this long at most. The input `start` has to meet the conditions. A loop is followed as
far as one of the `inputs` needs it. If that is not enough for all inputs, the solver names another one.
-/
def prove (w : Workshop) (c : Armv6M.Claim) (start : Values) (seconds : Nat) (inputs : List Values := []) :
    IO Outcome := do
  let some images := imageClaim c
    | return .failed "The code is too long for the search for a proof."
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let left : IO Nat := return max 1 ((deadline - (← IO.monoMsNow)) / 1000)
  let plansFor (inputs : List Values) : Except String Sat.Plans :=
    (Sat.plans images (inputs.map imageInput)).mapError (obstacle c inputs)
  let mut inputs := (start :: inputs).eraseDups
  let mut plans ← match plansFor inputs with
    | .ok plans => pure plans
    | .error reason => return .failed reason
  let mut known := Known.conditions
  -- every further input makes a plan longer, or adds to what is known
  for _ in [:searchStepLimit] do
    let some sides := Sat.Arm.sides c plans.left plans.right | return .failed "The plans do not fit."
    let some problem := Sat.Arm.problem c plans.left plans.right | return .failed "The plans do not fit."
    -- the rows that hold the target at the end of each side
    let (ra, rb) := (sides.left.row 1, sides.right.row 1)
    let oddKnown := [ra, rb].map fun r => Sat.Arm.knownBit r 0 true
    let spRow := (Sat.Arm.place ⟨13, by decide⟩).toNat
    let alignedKnown := [0, 1].map fun bit => Sat.Arm.knownBit spRow bit false
    let more := match known with
      | .conditions => []
      | .odd => oddKnown
      | .aligned => oddKnown ++ alignedKnown
    match ← Sat.solve w.dir (w.programs / "cadical") { problem with known := more ++ problem.known } (← left)
        (max 32 (max ra rb + 1)) with
    | .failed reason => return .failed reason
    | .contradiction steps =>
      match known with
      | .conditions =>
        match ← w.trySteps steps (draft start plans problem.families.length) (← left) with
        | .ok exported => return .proved exported
        | .error reason => return .failed reason
      | .odd => return .failed <| s!"{returnText c} for the end of both sides. A SAT solver found no other reason " ++
        "against the claim."
      | .aligned => return .failed <| "The code differs only if `sp` is not a multiple of four, which " ++
        "a processor never holds there, and no condition says so. Add the two conditions " ++
        "{\"register\": \"sp\", \"bit\": 0, \"equals\": 0} and {\"register\": \"sp\", \"bit\": 1, \"equals\": 0}."
    | .input rows =>
      let v := fromRows rows
      let further := inputs ++ [v]
      let next ← match plansFor further with
        | .ok next => pure next
        | .error reason => return .failed reason
      if next != plans then
        if deadline ≤ (← IO.monoMsNow) then
          return .failed s!"The time was up when {inputText v} turned out to need more steps."
        (inputs, plans) := (further, next)
        continue
      -- Both sides got to the end. The input shows something only if both have an odd number in the register for the
      -- return, so that both return, and if `sp` is a multiple of four, as it always is on a processor. If not, the
      -- solver looks again with that known.
      let row (i : Nat) := rows.getD i 0#32
      let odd := (row ra).getLsbD 0 && (row rb).getLsbD 0
      let aligned := v[13]!.toNat % 4 == 0
      if odd && aligned then return .refuted v
      match known with
      | .conditions => known := .odd
      -- the conditions may say themselves that `lr` is even, or that `sp` is not a multiple of four
      | .odd =>
        if !odd then
          return .failed <| "No permitted input leaves the lowest bit of the register for the return one at the " ++
            "end of both sides, so they never both return."
        known := .aligned
      | .aligned =>
        return .failed "The conditions rule out that `sp` is a multiple of four, which it always is on a processor."
  return .failed "Too many inputs turned out to need more steps."

end Matchmark.Prove.ArmEquivalent
