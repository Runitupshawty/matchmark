/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32
import Tests.Suite

/-! Instruction words with a known meaning, and words the model must refuse. -/

set_option autoImplicit false

namespace Tests.Decode

open Matchmark.RV32

/-- A jump to itself cannot have a finite return. -/
theorem selfJumpNeverReturns (e : Exit) (r : State) : ¬ Returns [0x0000006f#32] [] e 0 r := by
  intro h
  generalize hi : 0 = i at h
  induction h with
  | ret h =>
    rw [← hi] at h
    simp [step, Encoded.decode, decode, target, startingAt] at h
  | step h rest ih =>
    rw [← hi] at h
    simp [step, Encoded.decode, decode, target, startingAt] at h
    exact ih (by simp_all)

def cases : List (String × Word × Option Instr) := [
  ("add a0, a0, a1", 0x00b50533#32, some (.reg .add 10 10 11)),
  ("sub a0, t0, t1", 0x40628533#32, some (.reg .sub 10 5 6)),
  ("xor t1, a0, a1", 0x00b54333#32, some (.reg .xor 6 10 11)),
  ("or t0, a0, a1", 0x00b562b3#32, some (.reg .or 5 10 11)),
  ("and t0, a0, a1", 0x00b572b3#32, some (.reg .and 5 10 11)),
  ("srli t1, t1, 1", 0x00135313#32, some (.imm .srl 6 6 1)),
  ("slli a0, a0, 1", 0x00151513#32, some (.imm .sll 10 10 1)),
  ("srai a0, a0, 31", 0x41f55513#32, some (.imm .sra 10 10 31)),
  ("addi a0, a0, -1", 0xfff50513#32, some (.imm .add 10 10 0xffffffff)),
  ("lui a0, 0x12345", 0x12345537#32, some (.lui 10 0x12345000)),
  ("ret", 0x00008067#32, some .ret),
  ("lw a0, 0(a0)", 0x00052503#32, some (.load .word 10 10 0)),
  ("beq a0, a1, 8", 0x00b50463#32, some (.branch .eq 10 11 8)),
  ("jal x1 is not covered", 0x008000ef#32, none),
  ("mul a0, a0, a1", 0x02b50533#32, some (.reg .mul 10 10 11)),
  ("remu t1, a0, a1", 0x02b57333#32, some (.reg .remu 6 10 11)),
  ("mulw a0, a0, a1 for 64-bit processors is not covered", 0x02b5053b#32, none),
  ("ecall is not covered", 0x00000073#32, none),
  ("the all-zero word is not an instruction", 0x00000000#32, none)]

def suite : Suite where
  name := "decode"
  run _ := do
    return .all <| cases.map fun (name, w, expected) =>
      check s!"{name}: got {repr (decode w)}" (decode w = expected)

end Tests.Decode
