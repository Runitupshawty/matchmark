/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-!
# The processor model

What a small part of a 32-bit RISC-V processor (RV32I) does, one instruction at a time. Every
verdict is a statement about this model, so a mistake here is a mistake in every verdict.

Covered: register arithmetic, `lui`, six conditional branches, `jal x0` and `ret`.
Everything else (memory, calls, `auipc`, system instructions) decodes to `none`, and code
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
  else none

/-- The registers after one instruction. `ret` changes none. -/
def exec (r : Regs) : Instr → Regs
  | .reg op rd rs1 rs2 => write r rd (op.eval (read r rs1) (read r rs2))
  | .imm op rd rs1 value => write r rd (op.eval (read r rs1) value)
  | .lui rd value => write r rd value
  | .branch .. | .jump .. | .ret => r

/-- How the code ended: the address it jumped back to and what the registers held. -/
structure Exit where
  target : Word
  regs : Regs

/-- Whether the code jumped back to a multiple of four, as every processor can. -/
def Exit.Aligned (e : Exit) : Prop := e.target &&& 3#32 = 0#32

/-- What comes after an instruction. -/
inductive Next
  /-- the instruction with this number, counted from 0, and what the registers hold then -/
  | at (index : Nat) (r : Regs)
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
def step (code : List Word) (index : Nat) (r : Regs) : Option Next :=
  match code[index]?.bind decode with
  | none => none
  | some (.branch c a b offset) =>
    if c.eval (read r a) (read r b) then (target code index offset).map (Next.at · r)
    else some (.at (index + 1) r)
  | some (.jump offset) => (target code index offset).map (Next.at · r)
  | some .ret => some (.exit ⟨read r 1#5 &&& 0xfffffffe#32, r⟩)
  | some i => some (.at (index + 1) (exec r i))

/--
From instruction `index` on, with the registers `r`, the code gets to a `ret` and ends with `e`. Code
that gets stuck or runs forever ends with nothing.
-/
inductive Returns (code : List Word) (e : Exit) : Nat → Regs → Prop
  | ret {index : Nat} {r : Regs} (h : step code index r = some (.exit e)) : Returns code e index r
  | step {index : Nat} {r : Regs} {index' : Nat} {r' : Regs}
      (h : step code index r = some (.at index' r')) (rest : Returns code e index' r') :
      Returns code e index r

/-- Code cannot end in two ways. -/
theorem Returns.unique {code : List Word} {a b : Exit} {index : Nat} {r : Regs}
    (ha : Returns code a index r) (hb : Returns code b index r) : a = b := by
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
