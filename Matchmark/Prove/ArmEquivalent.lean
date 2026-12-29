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

/-- Why the search for a proof does not start: the first instruction of a side that it cannot take. -/
private def notStraight (c : Armv6M.Claim) : String :=
  let first (side : String) (code : List (BitVec 16)) : Option String :=
    let reached := Show.armReached code
    code.zipIdx.findSome? fun (w, index) => do
      unless reached[index]? == some true do none
      let text := s!"Instruction {index + 1} of the {side} code, {w.toHex}, is `{Show.armWord w}`"
      match Armv6M.decode w with
      | some (.branch ..) | some (.jump ..) => some s!"{text}, a branch."
      | some (.bx m) => if m.val = 14 then none else some s!"{text}, a return through another register."
      | _ => none
  let named := first "left" c.left <|> first "right" c.right
  let missing := ArmDifferent.notCovered "left" c.left c.align <|> ArmDifferent.notCovered "right" c.right c.align
  "The search for a proof covers only code without branches that returns with `bx lr`. " ++
    " ".intercalate (named.toList ++ (missing.map fun reason =>
      s!"A way through the code is not covered: {reason}" ++ if reason.endsWith "." then "" else ".").toList)

/-- Looks for a proof for about this long at most. The input `start` has to meet the conditions. -/
def prove (w : Workshop) (c : Armv6M.Claim) (start : Values) (seconds : Nat) : IO Outcome := do
  let some problem := Sat.Arm.problem c
    | return .failed (notStraight c)
  let began ← IO.monoMsNow
  let left : IO Nat := return max 1 (seconds - ((← IO.monoMsNow) - began) / 1000)
  -- the rows for the registers, and those that hold `lr` at the end of each side
  let ends := (Sat.Arm.endRows c).getD (0, 0)
  let count := max 32 (max ends.1 ends.2 + 1)
  let solve (problem : Sat.Problem) := do Sat.solve w.dir (w.programs / "cadical") problem (← left) count
  match ← solve problem with
  | .failed reason => return .failed reason
  | .contradiction steps =>
    match ← w.trySteps steps (draft start problem.families.length) (← left) with
    | .ok exported => return .proved exported
    | .error reason => return .failed reason
  | .input rows =>
    -- An input shows something only if both sides end with an odd `lr`, so that both return, and if `sp` is a
    -- multiple of four, as it always is on a processor. If not, the solver looks again with that known.
    let (ra, rb) := ends
    let row (rows : List RV32.Word) (i : Nat) := rows.getD i 0#32
    let odd (rows : List RV32.Word) := (row rows ra).getLsbD 0 && (row rows rb).getLsbD 0
    let aligned (rows : List RV32.Word) := (fromRows rows)[13]!.toNat % 4 == 0
    if odd rows && aligned rows then return .refuted (fromRows rows)
    let oddKnown := [ra, rb].map fun r => Sat.Arm.knownBit r 0 true
    let spRow := (Sat.Arm.place ⟨13, by decide⟩).toNat
    let alignedKnown := [0, 1].map fun bit => Sat.Arm.knownBit spRow bit false
    match ← solve { problem with known := oddKnown ++ problem.known } with
    | .failed reason => return .failed reason
    | .contradiction _ => return .failed <| "Code returns with `bx lr` only if the lowest bit of `lr` " ++
      "is one, and no condition says so for the end of both sides. A SAT solver found no other reason " ++
      "against the claim."
    | .input rows =>
      -- the conditions may say themselves that `lr` is even, or that `sp` is not a multiple of four
      if !odd rows then
        return .failed <| "No permitted input leaves the lowest bit of `lr` one at the end of both sides, " ++
          "so they never both return."
      if aligned rows then return .refuted (fromRows rows)
      match ← solve { problem with known := oddKnown ++ alignedKnown ++ problem.known } with
      | .failed reason => return .failed reason
      | .input rows =>
        if odd rows && aligned rows then return .refuted (fromRows rows)
        return .failed "The conditions rule out that `sp` is a multiple of four, which it always is on a processor."
      | .contradiction _ => return .failed <| "The code differs only if `sp` is not a multiple of four, which " ++
        "a processor never holds there, and no condition says so. Add the two conditions " ++
        "{\"register\": \"sp\", \"bit\": 0, \"equals\": 0} and {\"register\": \"sp\", \"bit\": 1, \"equals\": 0}."

end Matchmark.Prove.ArmEquivalent
