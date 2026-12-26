/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Workshop
import Tests.Suite

/-! Small claims and a handwritten proof that several groups of checks use. -/

namespace Tests.Samples

open Matchmark Matchmark.Prove RV32

def ret : Word := 0x00008067#32

/-- A claim about these two pieces of code, each with a `ret` at its end. -/
def claim (left right : List Word) (assume : List Cond := []) (mayDiffer : List Reg := []) :
    Claim :=
  { left := left ++ [ret], right := right ++ [ret], assume, mayDiffer }

/-- `add a0, a0, a1` against `add a0, a1, a0`. Both do the same. -/
def swapped : Claim := claim [0x00b50533#32] [0x00a58533#32]

/-- A handwritten proof for `swapped`. -/
def swappedProof : Draft where
  verdict := .equivalent
  proof :=
"  refine ⟨⟨fun _ => 0#32, by intro c hc; cases hc⟩, fun r _ => ?_⟩
  have h1 : decode 0x00b50533#32 = some (.reg .add 10#5 10#5 11#5) := by decide +kernel
  have h2 : decode 0x00a58533#32 = some (.reg .add 10#5 11#5 10#5) := by decide +kernel
  have h3 : decode 0x00008067#32 = some .ret := by decide +kernel
  have same : exec r (.reg .add 10#5 10#5 11#5) = exec r (.reg .add 10#5 11#5 10#5) := by
    simp only [exec, Op.eval]; rw [BitVec.add_comm]
  refine ⟨_, _, by simp [claim, run, h1, h3]; rfl, by simp [claim, run, h2, h3]; rfl, ?_⟩
  rw [same]
  exact ⟨rfl, fun _ _ => rfl⟩"

/-- `or a0, a0, a1` against `add a0, a0, a1`. They differ if both registers have a bit in common. -/
def orAdd : Claim := claim [0x00b56533#32] [0x00b50533#32]

/-- An input on which the two sides of `orAdd` differ. -/
def orAddInput : Input := [(10#5, 1#32), (11#5, 3#32)]

/--
`srai t0, a0, 31; xor a0, a0, t0; sub a0, a0, t0` against `srai t0, a0, 31; add a0, a0, t0; xor a0,
a0, t0`. Both do the same, but there is no proof yet.
-/
def absolute : Claim := claim [0x41f55293#32, 0x00554533#32, 0x40550533#32]
  [0x41f55293#32, 0x00550533#32, 0x00554533#32]

/-- The proof that a search has to find, or an error. -/
def proofOf (found : IO (Except String System.FilePath)) : IO System.FilePath := do
  match ← found with
  | .ok file => return file
  | .error e => throw <| IO.userError s!"a sample proof failed: {e}"

/--
Runs checks side by side, at most one for each processor core at a time. Most checks start Lean, and
too many at once would run out of time or memory on a small computer.
-/
def sideBySide (checks : List (IO Result)) : IO Result := do
  let tasks ← checks.mapM fun c => IO.asTask c
  return .all (← tasks.mapM fun task => IO.ofExcept task.get)

end Tests.Samples
