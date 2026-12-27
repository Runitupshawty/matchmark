/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.ArmDifferent
import Matchmark.Prove.Sat.ArmCheck
import Matchmark.Prove.Sat.Solve

/-!
# Looking for a proof that two pieces of Arm code do the same

The claim turns into clauses about single bits, as it does for RISC-V, and the same SAT solver looks for a
contradiction. If there is one, its steps make a proof for Lean's kernel. If there is none, the solver names
an input that shows a difference.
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
private def draft (start : Values) (families : Nat) : Draft :=
  let room := Sat.depthFor families
  { verdict := .equivalent
    imports := ["Matchmark.Prove.ArmRun", "Matchmark.Prove.Sat.ArmCheck", "Matchmark.Prove.Sat.Load"]
    lemmas := s!"load_steps last (Matchmark.Prove.Sat.Arm.problem claim) {room} \"steps.txt\"\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.Arm.equivalent_of_derived claim ({(ArmDifferent.input start).source})
    (by decide +kernel) {room} last (by decide +kernel)" }

/-- The input that the solver found, from the rows for the registers and those for the flags. -/
private def fromRows (rows : List RV32.Word) : Values :=
  let row (i : RV32.Reg) := rows.getD i.toNat 0#32
  let flags := [Armv6M.Flag.n, .z, .c, .v].map fun f =>
    if (row (Sat.Arm.flagPlace f)).getLsbD (Sat.Arm.flagBit f) then 1#32 else 0#32
  ((List.finRange 15).map (fun i => row (Sat.Arm.place i)) ++ flags).toArray

/-- Looks for a proof for about this long at most. The input `start` has to meet the conditions. -/
def prove (w : Workshop) (c : Armv6M.Claim) (start : Values) (seconds : Nat) : IO Outcome := do
  let some problem := Sat.Arm.problem c
    | return .failed "the code does not return, or has an instruction that the model does not cover"
  let began ← IO.monoMsNow
  let left : IO Nat := return max 1 (seconds - ((← IO.monoMsNow) - began) / 1000)
  let solve (problem : Sat.Problem) := do Sat.solve w.dir (w.programs / "cadical") problem (← left)
  match ← solve problem with
  | .failed reason => return .failed reason
  | .contradiction steps =>
    IO.FS.writeFile (w.dir / "steps.txt") steps
    match ← w.try (draft start problem.families.length) (← left) with
    | .ok exported => return .proved exported
    | .error _ => return .failed <| "A SAT solver found that no input can differ, but Lean's kernel " ++
      "did not get through its steps."
  | .input rows =>
    let input := fromRows rows
    if input[14]!.getLsbD 0 then return .refuted input
    -- With an even `lr` nothing returns, so this input shows nothing. Is there one with an odd `lr`?
    let odd := Sat.Arm.knownBit (Sat.Arm.place ⟨14, by decide⟩).toNat 0 true
    match ← solve { problem with known := odd :: problem.known } with
    | .input rows =>
      let input := fromRows rows
      -- the conditions may say themselves that `lr` is even
      if input[14]!.getLsbD 0 then return .refuted input
      return .failed "The conditions rule out that the lowest bit of `lr` is one, so nothing returns."
    | .failed reason => return .failed reason
    | .contradiction _ => return .failed <| "Code returns with `bx lr` only if the lowest bit of `lr` " ++
      "is one, and no condition says so. A SAT solver found no other reason against the claim."

end Matchmark.Prove.ArmEquivalent
