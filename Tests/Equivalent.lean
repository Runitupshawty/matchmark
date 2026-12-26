/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Prove.Equivalent
import Tests.Samples

/-! Checks the search for a proof that both pieces of code do the same, and how it ends. -/

namespace Tests.Equivalent

open Matchmark Matchmark.Prove Samples

-- Shift clauses must be available to the SAT proof search.
example : (Sat.opFamilies .sll 0 1 2).isSome = true := by decide
example : (Sat.opFamilies .srl 0 1 2).isSome = true := by decide
example : (Sat.opFamilies .sra 0 1 2).isSome = true := by decide

-- A cached calculation changes only the destination row and the reserved row count.
def cached : Sat.State :=
  { row := id, next := 32, families := [], known := [],
    results := [⟨.add, 10, 11, 29⟩], constants := [⟨7#32, 30⟩] }

example : (Sat.step cached (.reg .add 12#5 11#5 10#5)).map (·.row 12) = some 29 := by decide
example : (Sat.step cached (.reg .add 12#5 11#5 10#5)).map (·.families) = some [] := by rfl
example : (Sat.step cached (.lui 12#5 7#32)).map (·.row 12) = some 30 := by decide
example : (Sat.step cached (.reg .sub 12#5 11#5 10#5)).map (·.row 12) = some 32 := by decide

-- Repeating sums and shifts exercises reuse through both runs of a longer claim.
def longCode : List RV32.Word :=
  (List.replicate 100 [0x00b50533#32, 0x00151513#32]).flatten

def proved : List (String × Claim) := [
  ("200 identical sums and shifts", claim longCode longCode),
  ("swapped xor", claim [0x00b54533#32] [0x00a5c533#32]),
  ("swapped and", claim [0x00b57533#32] [0x00a5f533#32]),
  ("swapped or", claim [0x00b56533#32] [0x00a5e533#32]),
  ("comparison under a limit", withinLimit),
  ("limit excludes the boundary", claim [0x06453513#32] [0x00100513#32] [.below 10#5 100#32]),
  ("two limits", claim [0x06453513#32, 0x00a5b593#32] [0x00100513#32, 0x00100593#32]
    [.below 10#5 100#32, .below 11#5 10#32]),
  ("limit and fixed value", claim [0x06453513#32, 0x00a5b593#32] [0x00100513#32, 0x00100593#32]
    [.below 10#5 100#32, .eq 11#5 7#32]),
  ("the absolute value", absolute),
  ("the larger of two numbers", larger),
  ("signed comparison with constant", claim [0x00b52533#32] [0x00752513#32] [.eq 11#5 7#32]),
  ("unsigned comparison with constant", claim [0x00b53533#32] [0x00753513#32] [.eq 11#5 7#32]),
  ("signed comparison of equal values", claim [0x00a52533#32] [0x00000513#32]),
  ("unsigned comparison of equal values", claim [0x00a53533#32] [0x00000513#32]),
  ("signed comparison by flipping sign bits", claim [0x00b52533#32]
    [0x800002b7#32, 0x00554333#32, 0x0055c3b3#32, 0x00733533#32] [] [5#5, 6#5, 7#5]),
  -- The three operations, with the amount supplied in a register or in the instruction.
  ("left shift by three", claim [0x00b51533#32] [0x00351513#32] [.eq 11#5 3#32]),
  ("logical right shift by three", claim [0x00b55533#32] [0x00355513#32] [.eq 11#5 3#32]),
  ("arithmetic right shift by three", claim [0x40b55533#32] [0x40355513#32] [.eq 11#5 3#32]),
  ("left shift by zero", claim [0x00b51533#32] [0x00051513#32] [.eq 11#5 0#32]),
  ("logical right shift by zero", claim [0x00b55533#32] [0x00055513#32] [.eq 11#5 0#32]),
  ("arithmetic right shift by zero", claim [0x40b55533#32] [0x40055513#32] [.eq 11#5 0#32]),
  ("left shift by 31", claim [0x00b51533#32] [0x01f51513#32] [.eq 11#5 31#32]),
  ("logical right shift by 31", claim [0x00b55533#32] [0x01f55513#32] [.eq 11#5 31#32]),
  ("arithmetic right shift by 31", claim [0x40b55533#32] [0x41f55513#32] [.eq 11#5 31#32]),
  ("left shift by 63 wraps to 31", claim [0x00b51533#32] [0x01f51513#32] [.eq 11#5 63#32]),
  ("logical right shift by 63 wraps to 31", claim [0x00b55533#32] [0x01f55513#32] [.eq 11#5 63#32]),
  ("arithmetic right shift by 63 wraps to 31", claim [0x40b55533#32] [0x41f55513#32] [.eq 11#5 63#32]),
  ("logical right shift ignores high amount bits", claim [0x00b55533#32]
    [0x02058293#32, 0x00555533#32] [] [5#5]),
  ("arithmetic right shift ignores high amount bits", claim [0x40b55533#32]
    [0x02058293#32, 0x40555533#32] [] [5#5]),
  -- `sll a0, a0, a1` against adding 32 to the shift amount first.
  ("left shift ignores high amount bits", claim [0x00b51533#32]
    [0x02058293#32, 0x00551533#32] [] [5#5]),
  ("addition in the other order", swapped),
  -- `add a0, a0, a1` against `addi a0, a0, 7`
  ("a condition that is needed", claim [0x00b50533#32] [0x00750513#32] [.eq 11#5 7#32]),
  -- `li t0, 1`
  ("a register that may differ", claim [0x00100293#32] [] [] [5#5]),
  -- `neg a0, a0` against `not a0, a0; addi a0, a0, 1`
  ("two ways to negate", claim [0x40a00533#32] [0xfff54513#32, 0x00150513#32]),
  -- `addi x0, x0, 1`
  ("a write to `x0`", claim [0x00100013#32] []),
  -- `neg t0, a0; and a0, a0, t0` against `addi t0, a0, -1; not t0, t0; and a0, a0, t0`
  ("the lowest bit", claim [0x40a002b3#32, 0x00557533#32]
    [0xfff50293#32, 0xfff2c293#32, 0x00557533#32] [] [5#5]),
  -- `or a0, a0, a1` against `xor t0, a0, a1; and t1, a0, a1; add a0, t0, t1`
  ("a sum without a carry", claim [0x00b56533#32]
    [0x00b542b3#32, 0x00b57333#32, 0x00628533#32] [] [5#5, 6#5]),
  -- `lui t0, 0x80000; xor a0, a0, t0` against `lui t0, 0x80000; add a0, a0, t0`
  ("a sum in the highest bit", claim [0x800002b7#32, 0x00554533#32]
    [0x800002b7#32, 0x00550533#32]),
  -- `slli a0, a0, 3; add a0, a0, a1` against `slli a0, a0, 3; add a0, a1, a0`
  ("a sum after a shift", claim [0x00351513#32, 0x00b50533#32] [0x00351513#32, 0x00a58533#32]),
  -- `mv t0, a0; mv a0, a1; mv a1, t0` and the same with `t1`
  ("a swap through another register",
    claim [0x00050293#32, 0x00058513#32, 0x00028593#32] [0x00050313#32, 0x00058513#32, 0x00030593#32]
      [] [5#5, 6#5]),
  -- what comes after the first `ret` never runs: `addi a0, a0, 1; ret`, and a word that is no
  -- instruction
  ("code behind a `ret`", { swapped with left := swapped.left ++ [0x00150513#32, ret, 0#32] })]

/-- Claims that do not hold. The solver has to name an input that shows it. -/
def refuted : List (String × Claim) := [
  ("subtraction is not commutative", claim [0x40b50533#32] [0x40a58533#32]),
  ("different immediate constants", claim [0x00351513#32] [0x00251513#32]),
  ("signed and unsigned comparisons differ", claim [0x00b52533#32] [0x00b53533#32]),
  ("arithmetic and logical right shifts differ", claim [0x40b55533#32] [0x00b55533#32]),
  ("left shifts by one and two differ", claim [0x00151513#32] [0x00251513#32]),
  ("another result", claim [0x00150513#32] [0x00250513#32]),
  -- `li ra, 4`
  ("another return address", claim [0x00400093#32] [] [] [1#5]),
  ("limit includes the boundary", claim [0x06453513#32] [0x00100513#32] [.below 10#5 101#32]),
  ("another result below a limit", claim [0x06352513#32] [0x00100513#32] [.below 10#5 100#32]),
  -- `slli t0, a0, 13; xor t0, t0, a0; lui t1, 0x12345; xor t0, t0, t1; sltiu a0, t0, 1`
  -- against `li a0, 0`: a single input in four billion shows the difference
  ("a rare input", claim
    [0x00d51293#32, 0x00a2c2b3#32, 0x12345337#32, 0x0062c2b3#32, 0x0012b513#32] [0x00000513#32]
    [] [5#5, 6#5])]

def suite : Suite where
  name := "search for equivalence proofs"
  run := do
    let search (c : Claim) : IO Equivalent.Outcome := IO.FS.withTempDir fun dir => do
      Equivalent.prove (← Workshop.setUp dir c) 120
    let describe : Equivalent.Outcome → String
      | .proved _ => "proved"
      | .solved reason => s!"solved: {reason}"
      | .refuted input => s!"refuted: {repr input}"
      | .failed reason => s!"failed: {reason}"
    let group (cases : List (String × Claim)) (good : Claim → Equivalent.Outcome → Bool) :
        List (IO Result) :=
      cases.map fun (label, c) => do
        let outcome ← search c
        return check s!"{label}: {describe outcome}" (good c outcome)
    sideBySide <|
      group proved (fun _ outcome => outcome matches .proved _) ++
      group refuted (fun c outcome => match outcome with
        | .refuted input => (Different.simplify c input).isSome
        | _ => false) ++
      group [("conditions that nothing meets", claim [] [] [.below 10#5 0#32])]
        (fun _ outcome => outcome matches .failed _)

end Tests.Equivalent
