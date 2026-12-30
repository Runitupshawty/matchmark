/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Std.Data.HashMap
import Matchmark.Prove.Input
import Tests.Samples

/-!
# Code and claims about memory

Code for the tests is written like assembly: `lw a1 (-4) a0` is the word for `lw a1, -4(a0)`.
-/

set_option autoImplicit false

namespace Tests.Code

open Matchmark Matchmark.Prove RV32

/-! ## Instructions by name -/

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
def sub (rd rs1 rs2 : Reg) : Word := withRegs 0x40000033#32 0 rd rs1 rs2
def or' (rd rs1 rs2 : Reg) : Word := withRegs 0x33#32 6 rd rs1 rs2
def xor' (rd rs1 rs2 : Reg) : Word := withRegs 0x33#32 4 rd rs1 rs2
def and' (rd rs1 rs2 : Reg) : Word := withRegs 0x33#32 7 rd rs1 rs2
def andi (rd rs1 : Reg) (value : Int) : Word := withRegs (0x13#32 ||| BitVec.ofInt 32 value <<< 20) 7 rd rs1 0
def slt (rd rs1 rs2 : Reg) : Word := withRegs 0x33#32 2 rd rs1 rs2
def sltu (rd rs1 rs2 : Reg) : Word := withRegs 0x33#32 3 rd rs1 rs2
def slti (rd rs1 : Reg) (value : Int) : Word := withRegs (0x13#32 ||| BitVec.ofInt 32 value <<< 20) 2 rd rs1 0
def sltiu (rd rs1 : Reg) (value : Int) : Word := withRegs (0x13#32 ||| BitVec.ofInt 32 value <<< 20) 3 rd rs1 0
def slli (rd rs1 : Reg) (places : Nat) : Word := withRegs (0x13#32 ||| BitVec.ofNat 32 places <<< 20) 1 rd rs1 0
def srli (rd rs1 : Reg) (places : Nat) : Word := withRegs (0x13#32 ||| BitVec.ofNat 32 places <<< 20) 5 rd rs1 0
def srai (rd rs1 : Reg) (places : Nat) : Word :=
  withRegs (0x40000013#32 ||| BitVec.ofNat 32 places <<< 20) 5 rd rs1 0

/-- `lui` with the number that it puts into the register -/
def lui (rd : Reg) (value : Word) : Word := withRegs (0x37#32 ||| value) 0 rd 0 0

/-- A branch by less than 1024 bytes: `beq` for 0, `bne` for 1 and `bge` for 5 -/
def branch (kind : Nat) (rs1 rs2 : Reg) (offset : Int) : Word :=
  let offset : Word := .ofInt 32 offset
  withRegs (0x63#32 ||| offset >>> 12 <<< 31 ||| (offset >>> 5 &&& 63#32) <<< 25) kind
    ((offset >>> 1).setWidth 4 ++ (offset >>> 11).setWidth 1) rs1 rs2

def beq := branch 0
def bne := branch 1
def bge := branch 5

def jump (offset : Int) : Word :=
  let offset : Word := .ofInt 32 offset
  0x6f#32 ||| offset >>> 20 <<< 31 ||| (offset >>> 1 &&& 0x3ff#32) <<< 21 ||| (offset >>> 11 &&& 1#32) <<< 20 |||
    (offset >>> 12 &&& 0xff#32) <<< 12

/-- `jal ra` from the instruction with this number to this address. The code starts at `first`. -/
def call (first number to : Nat) : Word := jump ((to : Int) - (first + 4 * number : Nat)) ||| 0x80#32

/-- The words above are the instructions that their names say. -/
def named : List (Word × Instr) := [
  (lw a1 (-4) a0, .load .word a1 a0 (-4)), (lw zero 2044 sp, .load .word zero sp 2044),
  (lb a5 (-2048) t1, .load .byte a5 t1 (-2048)), (lh ra 2 s1, .load .half ra s1 2),
  (lbu a0 1 a1, .load .byteUnsigned a0 a1 1), (lhu a0 1 a1, .load .halfUnsigned a0 a1 1),
  (sw a1 (-4) a0, .store .word a0 a1 (-4)), (sw s1 2044 sp, .store .word sp s1 2044),
  (sb a2 31 a3, .store .byte a3 a2 31), (sh a2 (-32) a3, .store .half a3 a2 (-32)),
  (addi a0 a1 (-1), .imm .add a0 a1 (-1)), (add a0 a1 a2, .reg .add a0 a1 a2), (sub a0 a1 a2, .reg .sub a0 a1 a2),
  (or' a0 a1 a2, .reg .or a0 a1 a2), (andi a0 a1 (-1), .imm .and a0 a1 (-1)),
  (slt a0 a1 a2, .reg .slt a0 a1 a2), (sltu a0 a1 a2, .reg .sltu a0 a1 a2),
  (slti a0 a1 (-1), .imm .slt a0 a1 (-1)), (sltiu a0 a1 1, .imm .sltu a0 a1 1),
  (slli a3 a2 2, .imm .sll a3 a2 2), (srli a3 a2 31, .imm .srl a3 a2 31), (srai a3 a2 1, .imm .sra a3 a2 1),
  (lui a5 0x20000000, .lui a5 0x20000000),
  (beq a0 a1 (-12), .branch .eq a0 a1 (-12)), (bne a5 zero 1020, .branch .ne a5 zero 1020),
  (bge a1 a2 8, .branch .ge a1 a2 8), (jump (-20), .jump (-20)), (jump 1020, .jump 1020),
  (jump 703710, .jump 703710), (jump (-703710), .jump (-703710))]

/-! ## Claims -/

def fourAt (reg : Reg) : Cond := .multipleOf reg 4

/-- A claim about code that may use these parts of memory -/
def inMemory (memory : List Part) (left right : List Word) (mayDiffer : List Reg := [])
    (assume : List Cond := [fourAt a0]) : Claim :=
  { Samples.claim left right assume mayDiffer with memory }

/-- Two words from `a0`, and with `twoParts` two more from `a1` that are apart from them -/
def pair (access : Access := .write) : List Part := [⟨a0, 0, 8, access⟩]

def atA0 : Part := ⟨a0, 0, 8, .write⟩
def atA1 : Part := ⟨a1, 0, 8, .write⟩
def atA2 : Part := ⟨a2, 0, 8, .write⟩

def twoParts (left right : List Word) (mayDiffer : List Reg := []) : Claim :=
  inMemory [atA0, atA1] left right mayDiffer [fourAt a0, fourAt a1, .apart atA0 atA1]

def stack (access : Access) : List Part := [⟨sp, -16, 16, access⟩]

/-- Adds up ten words, with a pointer that moves to their end, against this code. -/
def tenWords (right : List Word) : Claim := inMemory [⟨a0, 0, 40, .read⟩]
  [addi a5 a0 40, addi a4 zero 0, lw a3 0 a0, addi a0 a0 4, add a4 a4 a3, bne a0 a5 (-12), addi a0 a4 0]
  right [a2, a3, a4, a5]

/-- Puts one number into ten words, from the first to the last. -/
def fill : List Word := [addi a5 a0 40, sw a1 0 a0, addi a0 a0 4, bne a0 a5 (-8)]

/-! ## Runs in the model -/

/-- The addresses of the bytes in this part -/
private def addresses (part : Region) : List Word := (List.range part.size).map (part.base + .ofNat 32 ·)

/--
Runs code that may use these parts of memory in the model, for at most so many steps. All registers and all bytes
of the parts are worked out after each step. Otherwise a run would work out the first ones again at each use.
-/
def runInModel (code : List Encoded) (parts : List Region) (limit index : Nat) (s : RV32.State) : Option Exit :=
  let places := parts.flatMap addresses
  let rec go : Nat → Nat → RV32.State → Option Exit
    | 0, _, _ => none
    | n + 1, index, now => match RV32.step code parts index now with
      | some (.at index now) =>
        let regs := (Array.range 32).map fun i => now.regs (.ofNat 5 i)
        let bytes : Std.HashMap Word (BitVec 8) := .ofList (places.map fun place => (place, now.mem place))
        go n index ⟨fun i => regs[i.toNat]!, fun place => bytes.getD place 0#8⟩
      | some (.exit e) => some e
      | none => none
  go limit index s

/-- What has to be the same at the end and is not -/
structure Differing where
  target : Bool
  registers : List Reg
  bytes : List Word
  deriving BEq, Repr

/--
Compares both sides in the model: the return address, all registers and all bytes in the parts of memory. There is
nothing to compare if the input breaks a condition or a side does not return within 1000 steps.
-/
def differing (c : Claim) (input : Input) : Differing :=
  let r := input.regs
  let parts := c.parts r
  match runInModel c.left parts 1000 0 input.state, runInModel c.right parts 1000 0 input.state with
  | some a, some b =>
    if c.assume.all fun cond => decide (cond.Holds r) then
      let count := (c.memory.filter (·.access != .scratch)).flatMap fun part => addresses (part.region r)
      { target := a.target != b.target
        registers := ((List.range 32).map (BitVec.ofNat 5)).filter fun i =>
          i ∉ c.mayDiffer && read a.regs i != read b.regs i
        bytes := (count.eraseDups.filter fun place => a.mem place != b.mem place).mergeSort fun a b =>
          a.toNat ≤ b.toNat }
    else ⟨false, [], []⟩
  | _, _ => ⟨false, [], []⟩

def differs (c : Claim) (input : Input) : Bool := differing c input != ⟨false, [], []⟩

end Tests.Code
