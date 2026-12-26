/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-!
# The processor model

What a small part of a 32-bit RISC-V processor (RV32I) does, one instruction at a time. Every
verdict is a statement about this model, so a mistake here is a mistake in every verdict.

Covered: the register-register and register-immediate arithmetic instructions, `lui`, and a final
`ret`. Everything else (memory, branches, jumps, `auipc`, system instructions) decodes to `none`,
and code containing it never gets a verdict.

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

/-- A decoded instruction. -/
inductive Instr
  /-- `op rd, rs1, rs2` -/
  | reg (op : Op) (rd rs1 rs2 : Reg)
  /-- `op rd, rs1, value` with the constant already extended to 32 bits -/
  | imm (op : Op) (rd rs1 : Reg) (value : Word)
  /-- `lui rd, value` with the constant already shifted into place -/
  | lui (rd : Reg) (value : Word)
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
  else if opcode = 0x33#7 then
    (decodeOp funct3 funct7).map fun op => .reg op rd rs1 rs2
  else if opcode = 0x13#7 then
    if funct3 = 1#3 ∨ funct3 = 5#3 then
      -- shifts by a constant: the amount is where rs2 would be
      (decodeOp funct3 funct7).map fun op => .imm op rd rs1 (rs2.setWidth 32)
    else
      (decodeOp funct3 0#7).map fun op => .imm op rd rs1 ((w.extractLsb' 20 12).signExtend 32)
  else none

/-- The registers after one instruction. `ret` changes none. -/
def exec (r : Regs) : Instr → Regs
  | .reg op rd rs1 rs2 => write r rd (op.eval (read r rs1) (read r rs2))
  | .imm op rd rs1 value => write r rd (op.eval (read r rs1) value)
  | .lui rd value => write r rd value
  | .ret => r

/-- How the code ended: the address it jumped back to and what the registers held. -/
structure Exit where
  target : Word
  regs : Regs

/--
Runs straight-line code from its first word. `none` means it contains something the model does not
cover, or does not end with its only `ret`.
-/
def run : List Word → Regs → Option Exit
  | [], _ => none
  | w :: rest, r =>
    match decode w with
    | none => none
    | some .ret => if rest.isEmpty then some ⟨read r 1#5 &&& 0xfffffffe#32, r⟩ else none
    | some i => run rest (exec r i)

end Matchmark.RV32
