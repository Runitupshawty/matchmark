/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

open Matchmark Matchmark.RV32

private def regs : Regs := fun i => if i = 2#5 then 100#32 else 0#32
private def part : Part := ⟨2#5, 4#32, 8, .write⟩

example : part.region regs = ⟨104#32, 8, true⟩ := by rfl
example : part.region (write regs 2#5 200#32) = ⟨204#32, 8, true⟩ := by rfl
example : (part.region regs).Has 111#32 1 := by decide
example : ¬ (part.region regs).Has 112#32 1 := by decide
example : (Part.region ⟨0#5, 0xfffffffe#32, 4, .scratch⟩ regs).Has 1#32 1 := by decide
example : ¬ (Part.region ⟨0#5, 0#32, 0, .write⟩ regs).Has 0#32 1 := by decide

private def claim (parts : List Part) : Claim := ⟨[], [], [], [], parts⟩
private def w : Part := ⟨0#5, 4#32, 4, .write⟩
private def r : Part := ⟨0#5, 4#32, 4, .read⟩
private def s : Part := ⟨0#5, 4#32, 4, .scratch⟩

example : (claim [s]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim [w, s]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, w, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim [r, s]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, r, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim [s]).mayDifferAt regs 8#32 := by
  simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read]
example : ¬ (claim []).mayDifferAt regs 4#32 := by simp [Claim.mayDifferAt, claim]
example : (Part.region ⟨2#5, 0#32, 4, .write⟩ regs).base =
    (Part.region ⟨0#5, 100#32, 4, .scratch⟩ regs).base := by decide
