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
def claim (left right : List Encoded) (assume : List Cond := []) (mayDiffer : List Reg := []) :
    Claim :=
  { left := left ++ [ret], right := right ++ [ret], assume, mayDiffer }

/-- The same claim, and the code may use memory: four bytes from `a0`, and a stack frame of 32 bytes. -/
def withMemory (c : Claim) : Claim :=
  { c with memory := [⟨10#5, 0#32, 4, .write⟩, ⟨2#5, -32#32, 32, .scratch⟩] }

/-- `add a0, a0, a1` against `add a0, a1, a0`. Both do the same. -/
def swapped : Claim := claim [0x00b50533#32] [0x00a58533#32]

/-- A handwritten proof for `swapped`. -/
def swappedProof : Draft where
  verdict := .equivalent
  proof :=
"  refine ⟨⟨⟨fun _ => 0#32, fun _ => 0#8⟩, by simp [claim, Claim.Allows]⟩, fun ⟨r, mem⟩ _ => ?_⟩
  have same : exec r (.reg .add 10#5 10#5 11#5) = exec r (.reg .add 10#5 11#5 10#5) := by
    simp only [exec, Op.eval]; rw [BitVec.add_comm]
  refine ⟨_, _, .step rfl (.ret rfl), .step rfl (.ret rfl), ?_, (fun i _ => ?_), ?_⟩
  · exact congrArg (read · 1#5 &&& 0xfffffffe#32) same
  · exact congrArg (read · i) same
  · intro address _
    rfl"

/-- `or a0, a0, a1` against `add a0, a0, a1`. They differ if both registers have a bit in common. -/
def orAdd : Claim := claim [0x00b56533#32] [0x00b50533#32]

/-- `mul a0, a0, a1` against itself. -/
def product : Claim := claim [0x02b50533#32] [0x02b50533#32]

/-- A handwritten proof for `product`. The model has `mul`, so there is one whatever the processor is. -/
def productProof : Draft where
  verdict := .equivalent
  proof :=
"  refine ⟨⟨⟨fun _ => 0#32, fun _ => 0#8⟩, by simp [claim, Claim.Allows]⟩, fun ⟨r, mem⟩ _ => ?_⟩
  exact ⟨_, _, .step rfl (.ret rfl), .step rfl (.ret rfl), rfl, fun _ _ => rfl, fun _ _ => rfl⟩"

/-- `div a0, a0, a1` against `divu a0, a0, a1`. They differ for numbers with a sign. -/
def quotients : Claim := claim [0x02b54533#32] [0x02b55533#32]

/-- An input on which the two sides of `quotients` differ: -4 divided by 2. -/
def quotientsInput : Input := { registers := [(10#5, 0xfffffffc#32), (11#5, 2#32)] }

/-- An input on which the two sides of `orAdd` differ. -/
def orAddInput : Input := { registers := [(10#5, 1#32), (11#5, 3#32)] }

/--
`andi a0, ra, 2` against `li a0, 0`. They differ only if `ra` is not a multiple of four. The code then
returns on some processors and ends in an error on others, so that there is no verdict.
-/
def misaligned : Claim := claim [0x0020f513#32] [0x00000513#32]

/--
`srai t0, a0, 31; xor a0, a0, t0; sub a0, a0, t0` against `srai t0, a0, 31; add a0, a0, t0; xor a0,
a0, t0`. Both do the same.
-/
def absolute : Claim := claim [0x41f55293#32, 0x00554533#32, 0x40550533#32]
  [0x41f55293#32, 0x00550533#32, 0x00554533#32]

/--
The larger of two unsigned numbers without a branch, once from `sltu t0, a0, a1` and once from
`sltu t0, a1, a0`. Both do the same.
-/
def larger : Claim := claim
  [0x00b532b3#32, 0x405002b3#32, 0x00b54333#32, 0x00537333#32, 0x00654533#32]
  [0x00a5b2b3#32, 0x405002b3#32, 0x00b54333#32, 0x00537333#32, 0x0065c533#32] [] [5#5, 6#5]

/-- The same maximum under a limit on an input. -/
def withinLimit : Claim := { larger with assume := [.below 10#5 100#32] }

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
