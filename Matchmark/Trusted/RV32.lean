/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

import Lean

/-!
# The processor model

What a small part of a 32-bit RISC-V processor (RV32I) does, one instruction at a time. Every
verdict is a statement about this model, so a mistake here is a mistake in every verdict.

Covered: register arithmetic, `lui`, loads and stores in allowed memory, six conditional branches,
`jal x0` and `ret`. Everything else (calls, `auipc`, system instructions) decodes to `none`, and code
that gets to such an instruction never gets a verdict.

RV32I processors differ in one thing: only those with compressed instructions can jump to an address
that is not a multiple of four. For the others that is an error. `ret` goes to every even address here,
and `Exit.Aligned` tells whether all processors can go there.

Source: The RISC-V Instruction Set Manual, Volume I, chapter "RV32I Base Integer Instruction Set".
-/

set_option autoImplicit false

namespace Matchmark.RV32

/-- A 32-bit machine word. -/
abbrev Word := BitVec 32

/-- A register number: `x0` to `x31`. -/
abbrev Reg := BitVec 5

/-- What the registers hold. Look values up with `read`, because `x0` always reads as zero. -/
abbrev Regs := Reg → Word

/-- The value of a register. `x0` is always zero. -/
def read (r : Regs) (i : Reg) : Word :=
  if i = 0#5 then 0#32 else r i

/-- The registers after storing `v` in register `i`. -/
def write (r : Regs) (i : Reg) (v : Word) : Regs :=
  fun j => if j = i then v else r j

/-- Memory holds one byte at each address. -/
abbrev Mem := Word → BitVec 8

/-- Registers and memory at one point in a run. -/
structure State where
  regs : Regs
  mem : Mem

/-- A part of memory that code may access. Addresses wrap around at 2^32. -/
structure Region where
  base : Word
  size : Nat
  writable : Bool

/-- All bytes of an access are within the same region. -/
def Region.Has (g : Region) (a : Word) (n : Nat) : Prop :=
  (a - g.base).toNat + n ≤ g.size

instance (g : Region) (a : Word) (n : Nat) : Decidable (g.Has a n) := by
  unfold Region.Has
  infer_instance

/-- An aligned access must fit in one region, writable for a store. -/
def allowed (parts : List Region) (a : Word) (n : Nat) (store : Bool) : Bool :=
  decide (a.toNat % n = 0) && parts.any (fun g =>
    decide (g.Has a n) && (!store || g.writable))

/-- Read bytes lowest first. -/
def readMem (m : Mem) (a : Word) : Nat → Word
  | 0 => 0#32
  | n + 1 => (readMem m (a + 1#32) n) <<< 8 ||| (m a).setWidth 32

/-- Write bytes lowest first. -/
def writeMem (m : Mem) (a : Word) (v : Word) : Nat → Mem
  | 0 => m
  | n + 1 => fun b => if b = a then v.setWidth 8 else writeMem m (a + 1#32) (v >>> 8) n b

/-- Reading a byte immediately after writing it gets its low eight bits. -/
theorem read_write_one (m : Mem) (a v : Word) :
    readMem (writeMem m a v 1) a 1 = (v.extractLsb' 0 8).setWidth 32 := by
  simp [readMem, writeMem]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Reading two bytes immediately after writing them gets the low sixteen bits. -/
theorem read_write_two (m : Mem) (a v : Word) :
    readMem (writeMem m a v 2) a 2 = (v.extractLsb' 0 16).setWidth 32 := by
  simp [readMem, writeMem]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Reading four bytes immediately after writing them gets the whole word. -/
theorem read_write_four (m : Mem) (a v : Word) :
    readMem (writeMem m a v 4) a 4 = v := by
  have h2 : a + 1#32 + 1#32 ≠ a := by bv_omega
  have h3 : a + 1#32 + 1#32 + 1#32 ≠ a := by bv_omega
  have h32 : a + 1#32 + 1#32 + 1#32 ≠ a + 1#32 := by bv_omega
  simp [readMem, writeMem, h2, h3, h32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Writing any number of bytes leaves all other addresses alone. -/
theorem write_other (m : Mem) (a v b : Word) (n : Nat)
    (h : ∀ k, k < n → b ≠ a + BitVec.ofNat 32 k) : writeMem m a v n b = m b := by
  induction n generalizing a v with
  | zero => rfl
  | succ n ih =>
    have h0 : b ≠ a := by simpa using h 0 (Nat.zero_lt_succ n)
    simp only [writeMem, ite_eq_right h0]
    apply ih
    intro k hk
    have hk' := h (k + 1) (Nat.succ_lt_succ hk)
    simp only [BitVec.ofNat_add] at hk'
    rw [BitVec.add_comm (BitVec.ofNat 32 k) 1#32, ← BitVec.add_assoc] at hk'
    exact hk'

/-- The size and extension of a load. -/
inductive Load
  | byte | byteUnsigned | half | halfUnsigned | word
  deriving DecidableEq, Repr

def Load.size : Load → Nat
  | .byte | .byteUnsigned => 1
  | .half | .halfUnsigned => 2
  | .word => 4

def Load.extend (op : Load) (v : Word) : Word :=
  match op with
  | .byte => (v.extractLsb' 0 8).signExtend 32
  | .half => (v.extractLsb' 0 16).signExtend 32
  | _ => v

/-- The size of a store. -/
inductive Store
  | byte | half | word
  deriving DecidableEq, Repr

def Store.size : Store → Nat
  | .byte => 1
  | .half => 2
  | .word => 4

/-- The ten arithmetic operations. -/
inductive Op
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  deriving DecidableEq, Repr

/-- What each operation computes. Shifts use the low five bits of the second value. -/
def Op.eval : Op → Word → Word → Word
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .sll, a, b => a <<< (b &&& 31#32)
  | .slt, a, b => if a.slt b then 1#32 else 0#32
  | .sltu, a, b => if a.ult b then 1#32 else 0#32
  | .xor, a, b => a ^^^ b
  | .srl, a, b => a >>> (b &&& 31#32)
  | .sra, a, b => a.sshiftRight' (b &&& 31#32)
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b

/-- The six branch conditions. -/
inductive Branch
  | eq | ne | lt | ge | ltu | geu
  deriving DecidableEq, Repr

/-- Compare register values using signed or unsigned order. -/
def Branch.eval : Branch → Word → Word → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => a.slt b
  | .ge, a, b => !a.slt b
  | .ltu, a, b => a.ult b
  | .geu, a, b => !a.ult b

/-- A decoded instruction. -/
inductive Instr
  /-- `op rd, rs1, rs2` -/
  | reg (op : Op) (rd rs1 rs2 : Reg)
  /-- `op rd, rs1, value` with the constant already extended to 32 bits -/
  | imm (op : Op) (rd rs1 : Reg) (value : Word)
  /-- `lui rd, value` with the constant already shifted into place -/
  | lui (rd : Reg) (value : Word)
  /-- A conditional branch, with its signed byte offset. -/
  | branch (condition : Branch) (rs1 rs2 : Reg) (offset : Word)
  /-- A jump without a link, with its signed byte offset. -/
  | jump (offset : Word)
  /-- Load from a base register plus signed offset. -/
  | load (op : Load) (rd rs1 : Reg) (offset : Word)
  /-- Store to a base register plus signed offset. -/
  | store (op : Store) (rs1 rs2 : Reg) (offset : Word)
  /-- `ret`, that is `jalr x0, 0(x1)` -/
  | ret
  deriving DecidableEq, Repr

/-- The operation chosen by the `funct3` and `funct7` fields. -/
def decodeOp (funct3 : BitVec 3) (funct7 : BitVec 7) : Option Op :=
  if funct7 = 0#7 then
    if funct3 = 0#3 then some .add
    else if funct3 = 1#3 then some .sll
    else if funct3 = 2#3 then some .slt
    else if funct3 = 3#3 then some .sltu
    else if funct3 = 4#3 then some .xor
    else if funct3 = 5#3 then some .srl
    else if funct3 = 6#3 then some .or
    else some .and
  else if funct7 = 0x20#7 then
    if funct3 = 0#3 then some .sub
    else if funct3 = 5#3 then some .sra
    else none
  else none

/-- Reads one instruction word. `none` means the model does not cover it. -/
def decode (w : Word) : Option Instr :=
  let opcode := w.extractLsb' 0 7
  let rd := w.extractLsb' 7 5
  let funct3 := w.extractLsb' 12 3
  let rs1 := w.extractLsb' 15 5
  let rs2 := w.extractLsb' 20 5
  let funct7 := w.extractLsb' 25 7
  if w = 0x00008067#32 then some .ret
  else if opcode = 0x37#7 then some (.lui rd (w &&& 0xfffff000#32))
  else if opcode = 0x63#7 then
    let offset := ((w.extractLsb' 31 1) ++ (w.extractLsb' 7 1) ++
      (w.extractLsb' 25 6) ++ (w.extractLsb' 8 4) ++ 0#1).signExtend 32
    let condition := if funct3 = 0#3 then some Branch.eq
      else if funct3 = 1#3 then some Branch.ne
      else if funct3 = 4#3 then some Branch.lt
      else if funct3 = 5#3 then some Branch.ge
      else if funct3 = 6#3 then some Branch.ltu
      else if funct3 = 7#3 then some Branch.geu else none
    condition.map fun c => .branch c rs1 rs2 offset
  else if opcode = 0x6f#7 ∧ rd = 0#5 then
    let offset := ((w.extractLsb' 31 1) ++ (w.extractLsb' 12 8) ++
      (w.extractLsb' 20 1) ++ (w.extractLsb' 21 10) ++ 0#1).signExtend 32
    some (.jump offset)
  else if opcode = 0x33#7 then
    (decodeOp funct3 funct7).map fun op => .reg op rd rs1 rs2
  else if opcode = 0x13#7 then
    if funct3 = 1#3 ∨ funct3 = 5#3 then
      -- shifts by a constant: the amount is where rs2 would be
      (decodeOp funct3 funct7).map fun op => .imm op rd rs1 (rs2.setWidth 32)
    else
      (decodeOp funct3 0#7).map fun op => .imm op rd rs1 ((w.extractLsb' 20 12).signExtend 32)
  else if opcode = 0x03#7 then
    let op := if funct3 = 0#3 then some Load.byte
      else if funct3 = 1#3 then some Load.half
      else if funct3 = 2#3 then some Load.word
      else if funct3 = 4#3 then some Load.byteUnsigned
      else if funct3 = 5#3 then some Load.halfUnsigned else none
    op.map fun o => .load o rd rs1 ((w.extractLsb' 20 12).signExtend 32)
  else if opcode = 0x23#7 then
    let op := if funct3 = 0#3 then some Store.byte
      else if funct3 = 1#3 then some Store.half
      else if funct3 = 2#3 then some Store.word else none
    op.map fun o => .store o rs1 rs2
      (((w.extractLsb' 25 7) ++ (w.extractLsb' 7 5)).signExtend 32)
  else none

/-- The registers after one instruction. `ret` changes none. -/
def exec (r : Regs) : Instr → Regs
  | .reg op rd rs1 rs2 => write r rd (op.eval (read r rs1) (read r rs2))
  | .imm op rd rs1 value => write r rd (op.eval (read r rs1) value)
  | .lui rd value => write r rd value
  | .branch .. | .jump .. | .load .. | .store .. | .ret => r

/-- How the code ended: the address it jumped back to and what the registers held. -/
structure Exit where
  target : Word
  regs : Regs
  mem : Mem

/-- Whether the code jumped back to a multiple of four, as every processor can. -/
def Exit.Aligned (e : Exit) : Prop := e.target &&& 3#32 = 0#32

/-- What comes after an instruction. -/
inductive Next
  /-- the instruction with this number, counted from 0, and what the registers hold then -/
  | at (index : Nat) (s : State)
  /-- the code returned -/
  | exit (e : Exit)

/-- A byte offset must name an instruction within this same list. -/
def target (code : List Word) (index : Nat) (offset : Word) : Option Nat :=
  let byte : Int := 4 * (index : Int) + offset.toInt
  if byte ≥ 0 ∧ byte % 4 = 0 ∧ byte / 4 < code.length then
    some (byte / 4).toNat
  else none

/--
Runs the instruction with this number. `none` means that the code has no such instruction, or that
the model does not cover it.
-/
def step (code : List Word) (parts : List Region) (index : Nat) (s : State) : Option Next :=
  let r := s.regs
  match code[index]?.bind decode with
  | none => none
  | some (.branch c a b offset) =>
    if c.eval (read r a) (read r b) then (target code index offset).map (Next.at · s)
    else some (.at (index + 1) s)
  | some (.jump offset) => (target code index offset).map (Next.at · s)
  | some (.load op rd rs offset) =>
    let a := read r rs + offset
    if allowed parts a op.size false then
      some (.at (index + 1) ⟨if rd = 0#5 then r else write r rd (op.extend (readMem s.mem a op.size)), s.mem⟩)
    else none
  | some (.store op rs1 rs2 offset) =>
    let a := read r rs1 + offset
    if allowed parts a op.size true then
      some (.at (index + 1) ⟨r, writeMem s.mem a (read r rs2) op.size⟩)
    else none
  | some .ret => some (.exit ⟨read r 1#5 &&& 0xfffffffe#32, r, s.mem⟩)
  | some i => some (.at (index + 1) ⟨exec r i, s.mem⟩)

/-- A run returns if its steps lead to an exit. -/
inductive Returns (code : List Word) (parts : List Region) (e : Exit) : Nat → State → Prop
  | ret {index : Nat} {s : State} (h : step code parts index s = some (.exit e)) : Returns code parts e index s
  | step {index : Nat} {s : State} {index' : Nat} {s' : State}
      (h : step code parts index s = some (.at index' s')) (rest : Returns code parts e index' s') :
      Returns code parts e index s

/-- Code cannot end in two ways. -/
theorem Returns.unique {code : List Word} {parts : List Region} {a b : Exit} {index : Nat} {s : State}
    (ha : Returns code parts a index s) (hb : Returns code parts b index s) : a = b := by
  induction ha with
  | ret h =>
    cases hb with
    | ret h' => rw [h] at h'; cases h'; rfl
    | step h' _ => rw [h] at h'; cases h'
  | step h _ ih =>
    cases hb with
    | ret h' => rw [h] at h'; cases h'
    | step h' rest => rw [h] at h'; cases h'; exact ih rest

end Matchmark.RV32
