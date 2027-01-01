/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import MatchmarkX86.Claim

/-! Three small claims with their proofs. -/
namespace MatchmarkX86.Examples
open X86 X86.Insn

/-- `mov rax, rdi; add rax, rsi` against `mov rax, rsi; add rax, rdi`, with every
flag -/
def sum : Claim where
  left := [[0x48, 0x89, 0xF8], [0x48, 0x01, 0xF0]]
  right := [[0x48, 0x89, 0xF0], [0x48, 0x01, 0xF8]]
  flags := [.cf, .pf, .af, .zf, .sf, .of]

/-- `xor eax, eax` against `mov eax, 0` -/
def zero : Claim where
  left := [[0x31, 0xC0]]
  right := [[0xB8, 0, 0, 0, 0]]

/-- The same, where the carry flag matters. `xor` clears it and `mov` leaves it alone. -/
def zeroCarry : Claim := { zero with flags := [.cf] }

def mov64 (a b : Gpr) : Instr := .move (.mov .b64 (.reg (.low a) (.reg (.low b))))
def add64 (a b : Gpr) : Instr :=
  .arithmetic (.alu .add .b64 (.inPlace (.reg (.low a) (.reg (.low b)))) .set)

theorem mov_rax_rdi : decode [0x48, 0x89, 0xF8] = some (mov64 .rax .rdi) := by decide +kernel
theorem add_rax_rsi : decode [0x48, 0x01, 0xF0] = some (add64 .rax .rsi) := by decide +kernel
theorem mov_rax_rsi : decode [0x48, 0x89, 0xF0] = some (mov64 .rax .rsi) := by decide +kernel
theorem add_rax_rdi : decode [0x48, 0x01, 0xF8] = some (add64 .rax .rdi) := by decide +kernel
theorem xor_eax_eax : decode [0x31, 0xC0] = some (.arithmetic
    (.alu .xor .b32 (.inPlace (.reg (.low .rax) (.reg (.low .rax)))) .set)) := by decide +kernel
theorem mov_eax_0 : decode [0xB8, 0, 0, 0, 0] =
    some (.move (.mov .b32 (.reg (.low .rax) (.imm 0#32)))) := by decide +kernel

theorem addFlags_comm {n : Nat} (a b : Bits n) (f : Flags) :
    addFlags a b (a + b) f = addFlags b a (b + a) f := by
  have h : b + a = a + b := BitVec.add_comm b a
  have and : b &&& a = a &&& b := BitVec.and_comm b a
  have or : b ||| a = a ||| b := BitVec.or_comm b a
  have xor : b ^^^ a = a ^^^ b := BitVec.xor_comm b a
  have over : (b ^^^ (a + b)) &&& (a ^^^ (a + b)) = (a ^^^ (a + b)) &&& (b ^^^ (a + b)) :=
    BitVec.and_comm _ _
  simp only [addFlags, h, and, or, xor, over]

theorem sum_equivalent : sum.Equivalent := by
  intro cpu r _
  simp only [sum, run, mov_rax_rdi, add_rax_rsi, mov_rax_rsi, add_rax_rdi]
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro g _
    cases g <;> first | rfl | exact BitVec.add_comm _ _
  · intro f _
    exact congrArg (Flags.get · f) (addFlags_comm (r.gpr.get .rdi) (r.gpr.get .rsi) r.flags)

theorem zeroed (x : Bits 32) : Bits.zext 64 (x ^^^ x) = Bits.zext 64 0#32 :=
  congrArg (Bits.zext 64) BitVec.xor_self

/-- The model lets the processor choose the auxiliary flag after `xor`, so each choice is a case. -/
theorem zero_equivalent : zero.Equivalent := by
  intro cpu r _
  simp only [zero, run, xor_eax_eax, mov_eax_0]
  intro free
  cases free
  case false =>
    refine ⟨?_, fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
    intro g _
    cases g <;> first | rfl | exact zeroed (Bits.zext 32 (r.gpr.get .rax))
  case true =>
    intro n
    refine ⟨?_, fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
    intro g _
    cases g <;> first | rfl | exact zeroed (Bits.zext 32 (r.gpr.get .rax))

/-- Registers in 64-bit mode, with the carry flag set -/
def start : Regs :=
  let r : Regs := default
  { r with
    cr0 := .ofBits 0x80000011#64
    efer := { r.efer with lme := true, lma := true }
    cs := .flatCode64 (.ofBits 0x33#16) 3#2
    flags := { r.flags with cf := true } }

theorem start_mode : start.in64BitMode = true := by decide +kernel

theorem zeroCarry_different : zeroCarry.Different := by
  refine ⟨(Encode.baseline .long64 []).cpu, start, start_mode, ?_⟩
  simp only [zeroCarry, zero, run, xor_eax_eax, mov_eax_0]
  intro free
  cases free
  · intro h
    exact Bool.false_ne_true (h.2.1 .cf (.head _))
  · intro n h
    exact Bool.false_ne_true (h.2.1 .cf (.head _))

end MatchmarkX86.Examples

/-! Only Lean's three standard axioms -/

/--
info: 'MatchmarkX86.Examples.sum_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.sum_equivalent
/--
info: 'MatchmarkX86.Examples.zero_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.zero_equivalent
/--
info: 'MatchmarkX86.Examples.zeroCarry_different' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms MatchmarkX86.Examples.zeroCarry_different
