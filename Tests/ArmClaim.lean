/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.ArmClaim

open Matchmark.Armv6M

private def impossible : Claim := {
  left := [0x4770#16], right := [0x4770#16]
  assume := [.eq ⟨0, by decide⟩ 0#32, .eq ⟨0, by decide⟩ 1#32]
  mayDiffer := [], compareFlags := false }

private theorem noInput (s : State) : ¬ impossible.Allows s := by
  simp [impossible, Claim.Allows, Cond.Holds]
  intro h₀ h₁
  rw [h₀] at h₁
  contradiction

theorem impossibleNotEquivalent : ¬ impossible.Equivalent := by
  intro h
  obtain ⟨s, hs⟩ := h.someInput
  exact noInput s hs

theorem impossibleNotDifferent : ¬ impossible.Different := by
  rintro ⟨s, _, _, hs, _⟩
  exact noInput s hs

private def evenState : State := ⟨fun _ => 0#32, ⟨false, false, false, false⟩⟩
private def noCondition : Claim := {
  left := [0x4008#16, 0x4770#16], right := [0x4008#16, 0x4008#16, 0x4770#16]
  assume := [], mayDiffer := [], compareFlags := false }

private theorem noReturn (e : Exit) : ¬ Returns noCondition.left false e 0 evenState := by
  intro h
  cases h with
  | ret h => simp [noCondition, step, decode] at h
  | step h rest =>
    simp [noCondition, step, decode] at h
    rcases h with ⟨rfl, rfl⟩
    cases rest with
    | ret h => simp [noCondition, step, decode, evenState, exec, write, low] at h
    | step h _ => simp [noCondition, step, decode, evenState, exec, write, low] at h

theorem noReturnNotEquivalent : ¬ noCondition.Equivalent := by
  intro h
  obtain ⟨a, b, ha, _, _⟩ := h.sameResult evenState (by simp [noCondition, Claim.Allows])
  exact noReturn a ha

private def testState : State := ⟨fun r => if r = ⟨0, by decide⟩ then 0x80000001#32 else 7#32,
  ⟨true, false, true, false⟩⟩

example : (Cond.flag .n true).Holds { testState with flags := ⟨true, false, false, false⟩ } := by decide
example : (Cond.flag .z true).Holds { testState with flags := ⟨false, true, false, false⟩ } := by decide
example : (Cond.flag .c true).Holds { testState with flags := ⟨false, false, true, false⟩ } := by decide
example : (Cond.flag .v true).Holds { testState with flags := ⟨false, false, false, true⟩ } := by decide
example : ¬ (Cond.below ⟨14, by decide⟩ 7#32).Holds testState := by decide
example : (Cond.bit ⟨0, by decide⟩ ⟨0, by decide⟩ true).Holds testState := by decide
example : (Cond.bit ⟨0, by decide⟩ ⟨31, by decide⟩ true).Holds testState := by decide
example : (Cond.bit ⟨0, by decide⟩ ⟨1, by decide⟩ false).Holds testState := by decide

private def strictClaim : Claim := {
  left := [], right := [], assume := [], mayDiffer := [], compareFlags := true }
private def exit0 : Exit := ⟨0#32, testState⟩
private def exitTarget : Exit := ⟨2#32, testState⟩
private def exitReg : Exit := ⟨0#32, ⟨fun _ => 0#32, testState.flags⟩⟩
private def exitFlags : Exit := ⟨0#32, { testState with flags := ⟨false, false, false, false⟩ }⟩

example : ¬ strictClaim.Agree exit0 exitTarget := by simp [Claim.Agree, strictClaim, exit0, exitTarget]
example : ¬ strictClaim.Agree exit0 exitReg := by
  intro h
  have bad := h.2.1 ⟨0, by decide⟩ (by simp [strictClaim])
  simp [exit0, exitReg, testState] at bad
example : ¬ strictClaim.Agree exit0 exitFlags := by
  intro h
  have bad := h.2.2 rfl
  simp [exit0, exitFlags, testState] at bad

/-- `ldr r0, [pc, #0]` and `bx lr` with the word 0x12345678 behind them, on both sides. -/
private def sameLoad (align : Bool) : Claim := {
  left := [0x4800#16, 0x4770#16, 0x5678#16, 0x1234#16], right := [0x4800#16, 0x4770#16, 0x5678#16, 0x1234#16]
  assume := [], mayDiffer := [], compareFlags := false, align }

/-- The same, with the word 0x12345679 on the right. -/
private def otherLoad (align : Bool) : Claim := { sameLoad align with
  right := [0x4800#16, 0x4770#16, 0x5679#16, 0x1234#16] }

private def oddState : State := ⟨fun _ => 1#32, ⟨false, false, false, false⟩⟩

private theorem loadNeedsAlign (e : Exit) (s : State) :
    ¬ Returns [0x4800#16, 0x4770#16, 0x5678#16, 0x1234#16] false e 0 s := by
  intro h
  cases h with
  | ret h => simp [step, decode] at h
  | step h _ => simp [step, decode] at h

/-- Without `align` the code that loads a word does not return, so the claim is not equivalent. -/
theorem unalignedLoadNotEquivalent : ¬ (sameLoad false).Equivalent := by
  intro h
  obtain ⟨a, b, ha, _, _⟩ := h.sameResult oddState (by simp [sameLoad, Claim.Allows])
  exact loadNeedsAlign a oddState ha

/-- Nor is it different, even where the loaded words differ. -/
theorem unalignedLoadNotDifferent : ¬ (otherLoad false).Different := by
  rintro ⟨s, a, b, _, ha, _⟩
  exact loadNeedsAlign a s ha
