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
  { row := .of (List.range 32), next := 32, families := [], known := [],
    results := Sat.Index.empty.add ⟨.add, 10, 11, 29⟩ (10 + 11), constants := Sat.learn .empty ⟨7#32, 30⟩ }

example : (Sat.step cached (.reg .add 12#5 11#5 10#5)).map (·.row 12) = some 29 := by decide
example : (Sat.step cached (.reg .add 12#5 11#5 10#5)).map (·.families) = some [] := by rfl
example : (Sat.step cached (.lui 12#5 7#32)).map (·.row 12) = some 30 := by decide
example : (Sat.step cached (.reg .sub 12#5 11#5 10#5)).map (·.row 12) = some 32 := by decide

-- Repeating sums and shifts exercises reuse through both runs of a longer claim.
def longCode : List RV32.Word :=
  (List.replicate 100 [0x00b50533#32, 0x00151513#32]).flatten

/--
`bne a0, a1, 1f; add a0, a0, a2; xori a0, a0, 5; j 2f; 1: sub a0, a1, a2; xori a0, a0, 5; 2: addi a0, a0, 7`
against the same with `beq` and the two parts in the other order. The last instruction of the second part on
the right side is given. It runs only if `a0` is equal to `a1`.
-/
def otherOrder (last : RV32.Word) : Claim := claim
  [0x00b51863#32, 0x00c50533#32, 0x00554513#32, 0x00c0006f#32, 0x40c58533#32, 0x00554513#32, 0x00750513#32]
  [0x00b50863#32, 0x40c58533#32, 0x00554513#32, 0x00c0006f#32, 0x00c50533#32, last, 0x00750513#32]

/-- `mv a0, a2`, once behind the branch `skip` over it, and once behind the branch `take` to it. -/
def opposite (skip take : RV32.Word) : Claim :=
  claim [skip, 0x00060513#32] [take, 0x0080006f#32, 0x00060513#32]

/-- `bltu a0, a1, 1f; li a0, 0; 1: ret`. It leaves `a0` alone if the branch is taken. -/
def limited : List RV32.Word := [0x00b56463#32, 0x00000513#32]

/--
`if (a0 < a1 + k) a0 += a2; else a0 ^= a3;` for `k` from 0 to 4. With `turned`, every condition is turned
around, and the two parts are in the other order.
-/
def fiveIfs (turned : Bool) : List RV32.Word := (List.range 5).flatMap fun k =>
  -- `addi t0, a1, k`
  (0x00058293#32 ||| BitVec.ofNat 32 k <<< 20) ::
    if turned then
      -- `bltu a0, t0, 1f; xor a0, a0, a3; j 2f; 1: add a0, a0, a2; 2:`
      [0x00556663#32, 0x00d54533#32, 0x0080006f#32, 0x00c50533#32]
    else
      -- `bgeu a0, t0, 1f; add a0, a0, a2; j 2f; 1: xor a0, a0, a3; 2:`
      [0x00557663#32, 0x00c50533#32, 0x0080006f#32, 0x00d54533#32]

/-- Claims in which the right side calculates and decides only what the left side does too. -/
def nothingNew : List (String × Claim) := [
  ("200 identical sums and shifts", claim longCode longCode),
  ("five `if`s twice", claim (fiveIfs false) (fiveIfs false)),
  ("five `if`s turned around", claim (fiveIfs false) (fiveIfs true)),
  -- `lui t0, 0x12345; addi t0, t0, 0x678; add a0, a0, t0` against the same with `ori`
  ("a number calculated in two ways", claim [0x123452b7#32, 0x67828293#32, 0x00550533#32]
    [0x123452b7#32, 0x6782e293#32, 0x00550533#32]),
  -- `mv t0, a0; mv a0, a1; mv a1, t0` and the same with `t1`
  ("a swap through another register",
    claim [0x00050293#32, 0x00058513#32, 0x00028593#32] [0x00050313#32, 0x00058513#32, 0x00030593#32]
      [] [5#5, 6#5]),
  -- `add a0, a0, a1` against `addi a0, a0, 7`
  ("a condition that says a number", claim [0x00b50533#32] [0x00750513#32] [.eq 11#5 7#32])]

/--
A loop that adds `a0` to `a2` for `a1` rounds, against three additions. A condition says that there are three
rounds: `1: add a2, a2, a0; addi a1, a1, -1; bnez a1, 1b` and `add a2, a2, a0` three times, then `li a1, 0`.
-/
def threeRounds : Claim := claim [0x00a60633#32, 0xfff58593#32, 0xfe059ce3#32]
  [0x00a60633#32, 0x00a60633#32, 0x00a60633#32, 0x00000593#32] [.eq 11#5 3#32]

def withBranches : List (String × Claim) := [
  -- `bgez a0, 1f; neg a0, a0; 1: ret`
  ("an absolute value with a branch",
    { absolute with left := [0x00055463#32, 0x40a00533#32, ret], mayDiffer := [5#5] }),
  ("the parts of an `if` in the other order", otherOrder 0x00554513#32),
  -- `bltu a0, a1, 1f; mv a0, a1; ret; 1: slli a0, a0, 3; ret` against the same with `j 2f` for the first `ret`
  ("two `ret`s against one", claim [0x00b56663#32, 0x00058513#32, ret, 0x00351513#32]
    [0x00b56663#32, 0x00058513#32, 0x0080006f#32, 0x00351513#32]),
  ("`beq` against `bne`", opposite 0x00b50463#32 0x00b51463#32),
  ("`blt` against `bge`", opposite 0x00b54463#32 0x00b55463#32),
  ("`bltu` against `bgeu`", opposite 0x00b56463#32 0x00b57463#32),
  -- `beqz a1, 1f; addi a0, a0, 1; 1: beqz a2, 2f; addi a0, a0, 2; 2: ret`, and the second `if` first
  ("two `if`s in the other order", claim [0x00058463#32, 0x00150513#32, 0x00060463#32, 0x00250513#32]
    [0x00060463#32, 0x00250513#32, 0x00058463#32, 0x00150513#32]),
  ("a branch that is always taken", claim limited [] [.below 10#5 100#32, .eq 11#5 100#32])]

/-- Claims about code that also has 16-bit instructions. -/
def mixed : List (String × Claim) := [
  -- `c.add a0, a1; c.jr ra` against `add a0, a1, a0; ret`
  ("a 16-bit sum", { swapped with left := [0x952e#16, 0x8082#16] }),
  -- `beqz a0, 1f; addi a0, a0, 1; 1: add a0, a0, a1`, each instruction once in each size
  ("a 16-bit branch over a 16-bit instruction", claim [0xc111#16, 0x0505#16, 0x952e#16]
    [0x00050463#32, 0x00150513#32, 0x00b50533#32]),
  ("a 16-bit branch over a 32-bit instruction", claim [0xc119#16, 0x00150513#32, 0x952e#16]
    [0x00050463#32, 0x00150513#32, 0x00b50533#32]),
  -- `bnez a0, 1f; j 2f; 1: addi a0, a0, 1; 2: add a0, a0, a1`
  ("a 16-bit jump", claim [0xe111#16, 0xa011#16, 0x0505#16, 0x952e#16]
    [0x00050463#32, 0x00150513#32, 0x00b50533#32]),
  -- `1: addi a2, a2, -1; add a0, a0, a1; bnez a2, 1b` for two rounds
  ("a 16-bit branch back over both sizes", claim [0x167d#16, 0x00b50533#32, 0xfe6d#16]
    [0x00b50533#32, 0x00b50533#32, 0x00000613#32] [.eq 12#5 2#32]),
  -- the claims in `mixedRefuted` with the right result
  ("a 16-bit jump over one instruction", claim [0xa011#16, 0x0505#16, 0x0509#16] [0x00250513#32]),
  ("a 32-bit jump over two instructions", claim [0x0080006f#32, 0x0505#16, 0x0505#16, 0x0509#16]
    [0x00250513#32]),
  -- `slli a0, a0, 3` and `sub a0, a0, a1`
  ("a 16-bit shift and subtraction", claim [0x050e#16, 0x8d0d#16] [0x00351513#32, 0x40b50533#32])]

/-- These hold only if a place in the code is counted in instructions of one size, or in halfwords. -/
def mixedRefuted : List (String × Claim) := [
  -- `j .+4; addi a0, a0, 1; addi a0, a0, 2` with 16-bit instructions leaves out one of them
  ("a 16-bit jump that leaves out nothing", claim [0xa011#16, 0x0505#16, 0x0509#16] [0x00350513#32]),
  ("a 16-bit jump that leaves out two instructions", claim [0xa011#16, 0x0505#16, 0x0509#16] []),
  -- `j .+8; addi a0, a0, 1; addi a0, a0, 1; addi a0, a0, 2`, where only the jump has 32 bits
  ("a 32-bit jump that leaves out one instruction",
    claim [0x0080006f#32, 0x0505#16, 0x0505#16, 0x0509#16] [0x00350513#32])]

def proved : List (String × Claim) := [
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
    [] [5#5, 6#5]),
  -- `xori a0, a0, 4` in place of `xori a0, a0, 5`
  ("a difference on one of the ways", otherOrder 0x00454513#32),
  ("`blt` against `bgeu`", opposite 0x00b54463#32 0x00b57463#32),
  ("a branch that is not always taken", claim limited [] [.below 10#5 101#32, .eq 11#5 100#32])]

/-- `1: addi a0, a0, -1; bnez a0, 1b` against itself -/
def loop : Claim := claim [0xfff50513#32, 0xfe051ee3#32] [0xfff50513#32, 0xfe051ee3#32]

/-- How many clauses the solver gets for a claim. -/
def clauses (c : Claim) : Option Nat :=
  (Sat.problem c c.left.length).map (·.cnf.clauses.size)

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
      group (nothingNew ++ proved ++ withBranches ++ mixed) (fun _ outcome => outcome matches .proved _) ++
      group (refuted ++ mixedRefuted) (fun c outcome => match outcome with
        | .refuted input => (Different.simplify c input).isSome
        | _ => false) ++
      group [("conditions that nothing meets", claim [] [] [.below 10#5 0#32])]
        (fun _ outcome => outcome matches .failed _) ++
      group [("a loop", loop)] (fun _ outcome => match outcome with
        | .failed reason => reason.contains "loops"
        | _ => false) ++
      -- if one clause is empty, there is nothing left for the solver
      (("three rounds", threeRounds) :: nothingNew).map (fun (label, c) =>
        return check s!"{label}: the solver has something to do" <|
          (Sat.problem c 1000).any (·.cnf.clauses.any (·.isEmpty))) ++
      -- the numbers from before there were branches, which must not make other claims harder
      [("swapped", swapped, 437), ("absolute", absolute, 1577), ("larger", larger, 1965)].map
        fun (label, c, most) => do
          let count := clauses c
          return check s!"{label}: {count} clauses and not {most} at most" (count.any (· ≤ most))

end Tests.Equivalent
