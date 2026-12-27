/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Challenge
import Matchmark.Prove.Memory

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


private def store : Word := 0x40b02023#32
private def ret : Word := 0x00008067#32

private theorem stuck {code : List Word} {parts : List Region} {index : Nat}
    (h : ∀ state, step code parts index state = none) (e : Exit) (state : State) :
    ¬ Returns code parts e index state := by
  intro returns
  cases returns with
  | ret h' => rw [h] at h'; cases h'
  | step h' _ => rw [h] at h'; cases h'

private theorem leftStuck {c : Claim} (h : ∀ e state, ¬ Returns c.left (c.parts state.regs) e 0 state) :
    ¬ c.Equivalent ∧ ¬ c.Different :=
  ⟨fun ⟨⟨r, hr⟩, same⟩ => have ⟨_, _, ha, _⟩ := same ⟨r, fun _ => 0#8⟩ hr; h _ _ ha,
    fun ⟨_, _, _, _, ha, _⟩ => h _ _ ha⟩

private def storeClaim (p : Part) : Claim :=
  ⟨[store, ret], [ret], [], [], [p]⟩

set_option maxRecDepth 4096 in
private theorem noStore (p : Part)
    (h : p = ⟨0#5, 1024#32, 4, .read⟩ ∨ p = ⟨0#5, 1020#32, 4, .write⟩ ∨
      p = ⟨0#5, 1024#32, 0, .write⟩) :
    ¬ (storeClaim p).Equivalent ∧ ¬ (storeClaim p).Different := by
  rcases h with rfl | rfl | rfl <;>
    apply leftStuck <;> intro e state <;>
    apply stuck (fun _ => ?_) <;>
    simp [storeClaim, store, ret, Claim.parts, Part.region,
      step, decode, allowed, Region.Has, RV32.read, Store.size]

example : ¬ (storeClaim ⟨0#5, 1024#32, 4, .read⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1024#32, 4, .read⟩).Different := noStore _ (Or.inl rfl)
example : ¬ (storeClaim ⟨0#5, 1020#32, 4, .write⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1020#32, 4, .write⟩).Different := noStore _ (Or.inr (Or.inl rfl))
example : ¬ (storeClaim ⟨0#5, 1024#32, 0, .write⟩).Equivalent ∧
    ¬ (storeClaim ⟨0#5, 1024#32, 0, .write⟩).Different := noStore _ (Or.inr (Or.inr rfl))

private def zeroExit : Exit := ⟨0#32, regs, fun _ => 0#8⟩
private def changedExit : Exit := ⟨0#32, regs, fun a => if a = 4#32 then 1#8 else 0#8⟩
example : ¬ (claim []).Agree regs zeroExit changedExit := by
  intro h
  have bad := h.2.2 4#32 (by simp [Claim.mayDifferAt, claim])
  simp [zeroExit, changedExit] at bad
example : ¬ (claim [w, s]).Agree regs zeroExit changedExit := by
  intro h
  have bad := h.2.2 4#32 (by simp [Claim.mayDifferAt, claim, w, s, Part.region, Region.Has, RV32.read])
  simp [zeroExit, changedExit] at bad
example : (claim [s]).Agree regs zeroExit changedExit := by
  refine ⟨rfl, (fun _ _ => rfl), ?_⟩
  intro address outside
  have h : address ≠ 4#32 := by
    intro eq
    subst address
    exact outside (by simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read])
  simp [zeroExit, changedExit, h]

#guard (Challenge.header (claim [w, s])).contains "  memory := [⟨0#5, 0x00000004#32, 4, .write⟩, ⟨0#5, 0x00000004#32, 4, .scratch⟩]"

-- A part that has a byte counts for it, even if it does not have the bytes behind it.
example : ¬ (claim [s, ⟨0#5, 4#32, 1, .write⟩]).mayDifferAt regs 4#32 := by
  simp [Claim.mayDifferAt, claim, s, Part.region, Region.Has, RV32.read]

-- A part at `x0` has a fixed address, whatever the registers function holds there.
example : (Part.region ⟨0#5, 4#32, 4, .write⟩ (fun _ => 100#32)).base = 4#32 := by rfl

-- The statement names every part, with its own register.
#guard (Challenge.header (claim [⟨2#5, 8#32, 4, .read⟩, ⟨31#5, 0#32, 2, .write⟩, s])).contains
  "  memory := [⟨2#5, 0x00000008#32, 4, .read⟩, ⟨31#5, 0x00000000#32, 2, .write⟩, ⟨0#5, 0x00000004#32, 4, .scratch⟩]"

/-- Both runs use the parts fixed by the registers on entry. -/
example (c : Claim) (h : c.Equivalent) (initial : State) (allowed : c.Allows initial.regs) :
    ∃ a b, Returns c.left (c.parts initial.regs) a 0 initial ∧
      Returns c.right (c.parts initial.regs) b 0 initial ∧ c.Agree initial.regs a b :=
  h.sameResult initial allowed

/-- Changing a base register does not move a part after entry. -/
private def movingCode : List Word := [0x00000113#32, 0x40b02023#32, 0x00008067#32]
private def initial : State := ⟨fun i => if i = 2#5 then 1024#32 else 0#32, fun _ => 0#8⟩
private def movingClaim : Claim := ⟨movingCode, movingCode, [], [], [⟨2#5, 0#32, 4, .write⟩]⟩
private def changed : State := ⟨write initial.regs 2#5 0#32, initial.mem⟩
example : step movingCode (movingClaim.parts initial.regs) 0 initial = some (.at 1 changed) := by rfl
example : step movingCode (movingClaim.parts initial.regs) 1 changed ≠ none := by
  simp [step, movingCode, movingClaim, Claim.parts, Part.region, initial, changed, RV32.read, write,
    decode, allowed, Region.Has, Store.size]
example : movingClaim.parts initial.regs = [⟨1024#32, 4, true⟩] := by rfl
example : read changed.regs 2#5 = 0#32 := by rfl

-- Parts can touch, overlap at one byte, wrap around, or contain each other.
private def partAt (base size : Nat) : Part := ⟨0#5, .ofNat 32 base, size, .write⟩
private def apartAt (a b : Part) : Prop := (Cond.apart a b).Holds regs

example : apartAt (partAt 4 4) (partAt 8 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : apartAt (partAt 8 4) (partAt 4 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 4 4) (partAt 7 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 7 4) (partAt 4 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 4294967294 4) (partAt 1 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 1 4) (partAt 4294967294 4) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 4 8) (partAt 6 1) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide
example : ¬ apartAt (partAt 6 1) (partAt 4 8) := by
  rw [apartAt, Cond.Holds, Matchmark.Prove.apart_iff]
  decide

#guard Challenge.cond (.multipleOf 10#5 4) == ".multipleOf 10#5 4"
#guard Challenge.cond (.apart (partAt 4 4) (partAt 8 4)) ==
  ".apart ⟨0#5, 0x00000004#32, 4, .write⟩ ⟨0#5, 0x00000008#32, 4, .write⟩"

example : (Cond.multipleOf 2#5 4).Holds regs := by decide
example : ¬ (Cond.multipleOf 2#5 8).Holds regs := by decide
