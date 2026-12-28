/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32

/-!
# Instructions by name

Code for the tests, written like assembly: `lw a1 (-4) a0` is the word for `lw a1, -4(a0)`.
-/

set_option autoImplicit false

namespace Tests.Code

open Matchmark RV32

abbrev zero : Reg := 0
abbrev ra : Reg := 1
abbrev sp : Reg := 2
abbrev t0 : Reg := 5
abbrev t1 : Reg := 6
abbrev s0 : Reg := 8
abbrev s1 : Reg := 9
abbrev a0 : Reg := 10
abbrev a1 : Reg := 11
abbrev a2 : Reg := 12
abbrev a3 : Reg := 13
abbrev a4 : Reg := 14
abbrev a5 : Reg := 15

/-- An instruction with its kind and its registers at their places. -/
private def withRegs (word : Word) (kind : Nat) (rd rs1 rs2 : Reg) : Word :=
  word ||| BitVec.ofNat 32 kind <<< 12 ||| rd.setWidth 32 <<< 7 ||| rs1.setWidth 32 <<< 15 ||| rs2.setWidth 32 <<< 20

private def load (op : Load) (rd : Reg) (offset : Int) (rs1 : Reg) : Word :=
  let kind := match op with
    | .byte => 0 | .half => 1 | .word => 2 | .byteUnsigned => 4 | .halfUnsigned => 5
  withRegs (0x03#32 ||| BitVec.ofInt 32 offset <<< 20) kind rd rs1 0

private def store (op : Store) (rs2 : Reg) (offset : Int) (rs1 : Reg) : Word :=
  let kind := match op with
    | .byte => 0 | .half => 1 | .word => 2
  let offset : Word := .ofInt 32 offset
  withRegs (0x23#32 ||| offset >>> 5 <<< 25) kind (offset.setWidth 5) rs1 rs2

def lb := load .byte
def lh := load .half
def lw := load .word
def lbu := load .byteUnsigned
def lhu := load .halfUnsigned
def sb := store .byte
def sh := store .half
def sw := store .word

def addi (rd rs1 : Reg) (value : Int) : Word := withRegs (0x13#32 ||| BitVec.ofInt 32 value <<< 20) 0 rd rs1 0
def add (rd rs1 rs2 : Reg) : Word := withRegs 0x33#32 0 rd rs1 rs2
def slli (rd rs1 : Reg) (places : Nat) : Word := withRegs (0x13#32 ||| BitVec.ofNat 32 places <<< 20) 1 rd rs1 0

/-- `lui` with the number that it puts into the register -/
def lui (rd : Reg) (value : Word) : Word := withRegs (0x37#32 ||| value) 0 rd 0 0

/-- A branch by less than 1024 bytes: `beq` for 0, `bne` for 1 and `bge` for 5 -/
def branch (kind : Nat) (rs1 rs2 : Reg) (offset : Int) : Word :=
  let offset : Word := .ofInt 32 offset
  withRegs (0x63#32 ||| offset >>> 12 <<< 31 ||| (offset >>> 5 &&& 63#32) <<< 25) kind
    ((offset >>> 1).setWidth 4 ++ (offset >>> 11).setWidth 1) rs1 rs2

def beq := branch 0
def bne := branch 1

/-- The words above are the instructions that their names say. -/
def named : List (Word × Instr) := [
  (lw a1 (-4) a0, .load .word a1 a0 (-4)), (lw zero 2044 sp, .load .word zero sp 2044),
  (lb a5 (-2048) t1, .load .byte a5 t1 (-2048)), (lh ra 2 s1, .load .half ra s1 2),
  (lbu a0 1 a1, .load .byteUnsigned a0 a1 1), (lhu a0 1 a1, .load .halfUnsigned a0 a1 1),
  (sw a1 (-4) a0, .store .word a0 a1 (-4)), (sw s1 2044 sp, .store .word sp s1 2044),
  (sb a2 31 a3, .store .byte a3 a2 31), (sh a2 (-32) a3, .store .half a3 a2 (-32)),
  (addi a0 a1 (-1), .imm .add a0 a1 (-1)), (add a0 a1 a2, .reg .add a0 a1 a2), (slli a3 a2 2, .imm .sll a3 a2 2),
  (lui a5 0x20000000, .lui a5 0x20000000),
  (beq a0 a1 (-12), .branch .eq a0 a1 (-12)), (bne a5 zero 1020, .branch .ne a5 zero 1020)]

end Tests.Code
