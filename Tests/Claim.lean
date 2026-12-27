/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim
import Tests.NoVerdict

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


private def storeClaim (p : Part) : Claim :=
  ⟨[Tests.NoVerdict.store, Tests.NoVerdict.ret], [Tests.NoVerdict.ret], [], [], [p]⟩

set_option maxRecDepth 4096 in
private theorem noStore (p : Part)
    (h : p = ⟨0#5, 1024#32, 4, .read⟩ ∨ p = ⟨0#5, 1020#32, 4, .write⟩ ∨
      p = ⟨0#5, 1024#32, 0, .write⟩) :
    ¬ (storeClaim p).Equivalent ∧ ¬ (storeClaim p).Different := by
  rcases h with rfl | rfl | rfl <;>
    apply Tests.NoVerdict.leftStuck <;> intro e state <;>
    apply Tests.NoVerdict.stuck (fun _ => ?_) <;>
    simp [storeClaim, Tests.NoVerdict.store, Tests.NoVerdict.ret, Claim.parts, Part.region,
      step, decode, allowed, Region.Has, RV32.read, Store.size]

example : ¬ (storeClaim ⟨0#5, 1024#32, 4, .read⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1024#32, 4, .read⟩).Different := noStore _ (Or.inl rfl)
example : ¬ (storeClaim ⟨0#5, 1020#32, 4, .write⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1020#32, 4, .write⟩).Different := noStore _ (Or.inr (Or.inl rfl))
example : ¬ (storeClaim ⟨0#5, 1024#32, 0, .write⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1024#32, 0, .write⟩).Different := noStore _ (Or.inr (Or.inr rfl))
