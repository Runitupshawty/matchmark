/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Variables

/-!
Small pairs of functions whose variables moved, and what the definitions in `Matchmark/Trusted/Variables.lean` answer
for them. Each expected answer is a theorem, so this file compiles only while the definitions give these answers. The
machine code is from an assembler.
-/

namespace Tests.Variables

open Matchmark RV32 Matchmark.Variables Matchmark.Calls

/-- The function that is compared. Its code starts at 0x1000 on the left and at 0x2000 on the right. -/
def f : Matchmark.Variables.Function :=
  { name := "f", left := 0x1000#32, right := 0x2000#32, args := [], results := [], stack := 0 }

/-- A claim about `f` with this code on each side and these variables. -/
def claim (f : Matchmark.Variables.Function) (left right : List Word) (variables : List Variable) :
    Matchmark.Variables.Claim :=
  { function := f, left := [⟨0x1000#32, left.map .word⟩], right := [⟨0x2000#32, right.map .word⟩], calls := [],
    variables }

/-- A variable of four bytes: `x` at 0x9000 on the left and at 0xa000 on the right -/
def x : Variable := { name := "x", left := 0x9000#32, right := 0xa000#32, size := 4 }

def stack : Stack := ⟨0x7000, 0x8000⟩

/-- One call of `f`: the return address is 0x100, the stack pointer 0x7f00, and memory holds zeros. -/
def start : State :=
  ⟨fun i => if i = 1#5 then 0x100#32 else if i = 2#5 then 0x7f00#32 else 0#32, fun _ => 0#8⟩

/-- Memory that holds zeros is the same on both sides. -/
theorem zeros {V : List Variable} {memory : List Calls.Memory} {S T : Stack} {r q : Regs}
    (noWords : ∀ y ∈ V, y.words = []) : SameMemory V memory S T r q (fun _ => 0#8) (fun _ => 0#8) :=
  ⟨fun _ _ _ _ => rfl, fun y hy o ho => by rw [noWords y hy] at ho; cases ho⟩

/-- A call that counts, of a claim without parts, without registers that hold an address and without `gp`. -/
theorem alike_of_zeros {c : Matchmark.Variables.Claim} (ready : c.function.Ready stack start.regs)
    (apart : c.Apart stack stack) (noParts : c.function.memory = []) (noAddresses : c.function.addresses = [])
    (gp : c.gp = none) (noWords : ∀ y ∈ c.variables, y.words = []) : c.Alike c.function stack stack start start where
  left := ready
  right := ready
  apart := apart
  registers i _ := by simp [Function.SameValue, noAddresses]
  gp := by simp [Claim.GlobalPointer, gp]
  memory := zeros noWords
  shape := by rw [noParts]; exact apart.shape

/-- A load or a store may use this address, which a run computes. -/
theorem at_address {parts : List Region} {a : Word} (b : Word) {n : Nat} {store : Bool} (h : a = b)
    (ok : allowed parts b n store = true) : allowed parts a n store = true :=
  h ▸ ok

/-! ## A counter that moved -/

/-- `x++`: `lui a5, 0x9; lw a4, 0(a5); addi a4, a4, 1; sw a4, 0(a5); ret`, and `lui a5, 0xa` on the right -/
def counter : Matchmark.Variables.Claim := claim f
  [0x000097b7#32, 0x0007a703#32, 0x00170713#32, 0x00e7a023#32, 0x00008067#32]
  [0x0000a7b7#32, 0x0007a703#32, 0x00170713#32, 0x00e7a023#32, 0x00008067#32] [x]

theorem counter_moved : counter.Equivalent := by
  refine ⟨⟨stack, stack, start, start, alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl rfl rfl
    (by decide)⟩, fun S T s t alike => ?_⟩
  have leftRun := (stops_plain (pc' := 0x1004#32) (.lui 15#5 0x9000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_load (pc' := 0x1008#32) (op := .word) (base := 15#5) (rd := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x100c#32) (.imm .add 14#5 14#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x1010#32) (op := .word) (base := 15#5) (source := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9000#32 (by rfl) rfl) <|
    stops_ret rfl rfl rfl : (counter.leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_plain (pc' := 0x2004#32) (.lui 15#5 0xa000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_load (pc' := 0x2008#32) (op := .word) (base := 15#5) (rd := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x200c#32) (.imm .add 14#5 14#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x2010#32) (op := .word) (base := 15#5) (source := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa000#32 (by rfl) rfl) <|
    stops_ret rfl rfl rfl : (counter.rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun ?_ ?_ ⟨⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩,
    ⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩, ?_, nofun, ?_⟩
  · rfl
  · rfl
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · exact alike.apart.write_left (x := x) (by decide) (o := 0) (by decide) s.mem _ inStack
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · exact alike.apart.write_right (x := x) (by decide) (o := 0) (by decide) t.mem _ inStack
  · intro y hy kind
    simp only [counter, claim, List.mem_singleton] at hy
    subst hy
    cases kind
  · have same := alike.memory.read (x := x) (by decide) (by decide) (by decide) (o := 0) (by decide)
    show SameMemory _ _ _ _ _ _
      (writeMem s.mem (x.left + .ofNat 32 0) (readMem s.mem (x.left + .ofNat 32 0) 4 + 1#32) 4)
      (writeMem t.mem (x.right + .ofNat 32 0) (readMem t.mem (x.right + .ofNat 32 0) 4 + 1#32) 4)
    rw [same]
    exact alike.memory.write (by decide) alike.apart.shape (by decide) (by decide) (by decide) _

end Tests.Variables
