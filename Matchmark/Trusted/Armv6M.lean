/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-! Armv6-M registers, flags, and the supported instruction encodings.

Source: Armv6-M Architecture Reference Manual, DDI 0419E, sections A5.1, A5.2, A6.3, A6.7 and B1.4:
https://developer.arm.com/documentation/ddi0419/latest
Anything outside these encodings is not covered. The chip stores the lowest byte of a number first.
-/

set_option autoImplicit false

namespace Matchmark.Armv6M

abbrev Word := BitVec 32
/-- The fifteen registers r0 through r14; the program counter is kept separately. -/
abbrev Reg := Fin 15
abbrev Regs := Reg → Word

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Most instruction operands use r0 through r7; register CMP, MOV and ADD can also use r8 through r14. -/
abbrev LowReg := BitVec 3

/-- Convert a low register number to a register in the full bank. -/
def low (r : LowReg) : Reg := ⟨r.toNat, by have := r.isLt; omega⟩

/-- The ways to extend a byte or halfword to a whole register, and to reverse the order of bytes. -/
inductive ByteOp | sxth | sxtb | uxth | uxtb | rev | rev16 | revsh
  deriving DecidableEq, Repr

/-- The conditions of a branch, in the order of their encodings (manual A6.3, table A6-1). -/
inductive Condition | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr

/-- Whether a branch with this condition is taken (manual A6.3, table A6-1). -/
def Condition.holds (f : Flags) : Condition → Bool
  | .eq => f.z
  | .ne => !f.z
  | .cs => f.c
  | .cc => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)

/-- The condition with this encoding. In a branch 1110 is the undefined instruction UDF and 1111 is SVC. -/
def Condition.decode (cond : BitVec 4) : Option Condition :=
  [.eq, .ne, .cs, .cc, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le][cond.toNat]?

inductive Instr
  | adds (rd rn rm : LowReg)
  | subs (rd rn rm : LowReg)
  | movs (rd : LowReg) (value : BitVec 8)
  | ands (rd rm : LowReg)
  | eors (rd rm : LowReg)
  | orrs (rd rm : LowReg)
  | bics (rd rm : LowReg)
  | mvns (rd rm : LowReg)
  | lsls (rd rm : LowReg)
  | lsrs (rd rm : LowReg)
  | asrs (rd rm : LowReg)
  | rors (rd rm : LowReg)
  | adcs (rd rm : LowReg)
  | sbcs (rd rm : LowReg)
  | bytes (op : ByteOp) (rd rm : LowReg)
  | addsConst (rd rn : LowReg) (value : BitVec 8)
  | subsConst (rd rn : LowReg) (value : BitVec 8)
  | rsbs (rd rn : LowReg)
  | lslsConst (rd rm : LowReg) (amount : BitVec 5)
  | lsrsConst (rd rm : LowReg) (amount : BitVec 5)
  | asrsConst (rd rm : LowReg) (amount : BitVec 5)
  | cmpConst (rn : LowReg) (value : BitVec 8)
  | cmp (rn rm : Reg)
  | mov (rd rm : Reg)
  | add (rdn rm : Reg)
  | nop
  | cmn (rn rm : LowReg)
  | tst (rn rm : LowReg)
  /-- `ldr Rt, [pc, #4 * offset]`, which loads a word that stands behind the code. -/
  | ldrPc (rt : LowReg) (offset : BitVec 8)
  /-- `b<c>`, which goes on `2 + offset` halfwords further if the condition holds. The offset has a sign. -/
  | branch (c : Condition) (offset : BitVec 8)
  /-- `b`, which always goes on `2 + offset` halfwords further. The offset has a sign. -/
  | jump (offset : BitVec 11)
  /-- `bx Rm`, which returns to the address in `Rm`. -/
  | bx (rm : Reg)
  deriving DecidableEq, Repr

/-- Reads one halfword. `none` means the encoding is not covered. -/
def decode (w : BitVec 16) : Option Instr :=
  let rd := w.extractLsb' 0 3
  let rn := w.extractLsb' 3 3
  let rm := w.extractLsb' 6 3
  let amount := w.extractLsb' 6 5
  -- A5.2 and A6.7 LSL (immediate), encoding T1; zero is MOV (register), T2.
  if w.extractLsb' 11 5 = 0x00#5 then some (.lslsConst rd rn amount)
  -- A5.2 and A6.7 LSR and ASR (immediate), encoding T1.
  else if w.extractLsb' 11 5 = 0x01#5 then some (.lsrsConst rd rn amount)
  else if w.extractLsb' 11 5 = 0x02#5 then some (.asrsConst rd rn amount)
  -- ADDS Rd, Rn, Rm: A5.2 and A6.7 ADD (register), encoding T1.
  else if w.extractLsb' 9 7 = 0x0c#7 then some (.adds rd rn rm)
  -- SUBS Rd, Rn, Rm: A5.2 and A6.7 SUB (register), encoding T1.
  else if w.extractLsb' 9 7 = 0x0d#7 then some (.subs rd rn rm)
  -- ADDS and SUBS Rd, Rn, #imm3: A5.2 and A6.7, encoding T1.
  else if w.extractLsb' 9 7 = 0x0e#7 then some (.addsConst rd rn (rm.setWidth 8))
  else if w.extractLsb' 9 7 = 0x0f#7 then some (.subsConst rd rn (rm.setWidth 8))
  -- ADDS and SUBS Rdn, #imm8: A5.2 and A6.7, encoding T2.
  else if w.extractLsb' 11 5 = 0x06#5 then
    some (.addsConst (w.extractLsb' 8 3) (w.extractLsb' 8 3) (w.extractLsb' 0 8))
  else if w.extractLsb' 11 5 = 0x07#5 then
    some (.subsConst (w.extractLsb' 8 3) (w.extractLsb' 8 3) (w.extractLsb' 0 8))
  -- RSBS Rd, Rn, #0: A5.2 and A6.7 RSB (immediate), encoding T1.
  else if w.extractLsb' 6 10 = 0x109#10 then some (.rsbs rd rn)
  -- MOVS Rd, #imm8: A5.2 and A6.7 MOV (immediate), encoding T1.
  else if w.extractLsb' 11 5 = 0x04#5 then
    some (.movs (w.extractLsb' 8 3) (w.extractLsb' 0 8))
  -- ANDS Rdn, Rm: A5.2 and A6.7 AND (register), encoding T1.
  else if w.extractLsb' 6 10 = 0x100#10 then some (.ands rd rn)
  -- EORS, ORRS, BICS and MVNS: A5.2 and A6.7, encoding T1.
  else if w.extractLsb' 6 10 = 0x101#10 then some (.eors rd rn)
  else if w.extractLsb' 6 10 = 0x10c#10 then some (.orrs rd rn)
  else if w.extractLsb' 6 10 = 0x10e#10 then some (.bics rd rn)
  else if w.extractLsb' 6 10 = 0x10f#10 then some (.mvns rd rn)
  -- LSL, LSR, ASR and ROR (register): A5.2 and A6.7, encoding T1.
  else if w.extractLsb' 6 10 = 0x102#10 then some (.lsls rd rn)
  else if w.extractLsb' 6 10 = 0x103#10 then some (.lsrs rd rn)
  else if w.extractLsb' 6 10 = 0x104#10 then some (.asrs rd rn)
  else if w.extractLsb' 6 10 = 0x107#10 then some (.rors rd rn)
  -- ADCS and SBCS Rdn, Rm: A5.2 and A6.7 ADC and SBC (register), encoding T1.
  else if w.extractLsb' 6 10 = 0x105#10 then some (.adcs rd rn)
  else if w.extractLsb' 6 10 = 0x106#10 then some (.sbcs rd rn)
  -- SXTH, SXTB, UXTH and UXTB: A5.2 and A6.7, encoding T1. Rm stands where other instructions have Rn.
  else if w.extractLsb' 6 10 = 0x2c8#10 then some (.bytes .sxth rd rn)
  else if w.extractLsb' 6 10 = 0x2c9#10 then some (.bytes .sxtb rd rn)
  else if w.extractLsb' 6 10 = 0x2ca#10 then some (.bytes .uxth rd rn)
  else if w.extractLsb' 6 10 = 0x2cb#10 then some (.bytes .uxtb rd rn)
  -- REV, REV16 and REVSH: A5.2 and A6.7, encoding T1.
  else if w.extractLsb' 6 10 = 0x2e8#10 then some (.bytes .rev rd rn)
  else if w.extractLsb' 6 10 = 0x2e9#10 then some (.bytes .rev16 rd rn)
  else if w.extractLsb' 6 10 = 0x2eb#10 then some (.bytes .revsh rd rn)
  -- CMP (immediate), A5.2 and A6.7, encoding T1.
  else if w.extractLsb' 11 5 = 0x05#5 then
    some (.cmpConst (w.extractLsb' 8 3) (w.extractLsb' 0 8))
  -- CMP, CMN and TST (register), A5.2 and A6.7, encoding T1.
  else if w.extractLsb' 6 10 = 0x10a#10 then some (.cmp (low rd) (low rn))
  else if w.extractLsb' 6 10 = 0x10b#10 then some (.cmn rd rn)
  else if w.extractLsb' 6 10 = 0x108#10 then some (.tst rd rn)
  -- CMP (register), A5.2 and A6.7, encoding T2; two low registers or PC are UNPREDICTABLE.
  else if w.extractLsb' 8 8 = 0x45#8 then
    let n := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat
    let m := (w.extractLsb' 3 4).toNat
    if h : n < 15 ∧ m < 15 ∧ ¬ (n < 8 ∧ m < 8) then some (.cmp ⟨n, h.1⟩ ⟨m, h.2.1⟩) else none
  -- ADD Rdn, Rm: A5.2 and A6.7 ADD (register), encoding T2, and ADD (SP plus register), encodings T1 and T2,
  -- which add the same two registers. PC as either register is not covered.
  else if w.extractLsb' 8 8 = 0x44#8 then
    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat
    let m := (w.extractLsb' 3 4).toNat
    if h : d < 15 ∧ m < 15 then some (.add ⟨d, h.1⟩ ⟨m, h.2⟩) else none
  -- MOV Rd, Rm: A5.2 and A6.7 MOV (register), encoding T1. PC as either register is not covered.
  else if w.extractLsb' 8 8 = 0x46#8 then
    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat
    let m := (w.extractLsb' 3 4).toNat
    if h : d < 15 ∧ m < 15 then some (.mov ⟨d, h.1⟩ ⟨m, h.2⟩) else none
  -- LDR Rt, [PC, #imm8 * 4]: A5.2 and A6.7 LDR (literal), encoding T1.
  else if w.extractLsb' 11 5 = 0x09#5 then some (.ldrPc (w.extractLsb' 8 3) (w.extractLsb' 0 8))
  -- BX Rm: A5.2 and A6.7 BX, encoding T1. The lowest three bits should be zero. PC is UNPREDICTABLE.
  else if w.extractLsb' 7 9 = 0x08e#9 ∧ rd = 0#3 then
    let m := (w.extractLsb' 3 4).toNat
    if h : m < 15 then some (.bx ⟨m, h⟩) else none
  -- B<c> label: A5.2 and A6.7 B, encoding T1.
  else if w.extractLsb' 12 4 = 0xd#4 then
    (Condition.decode (w.extractLsb' 8 4)).map fun c => .branch c (w.extractLsb' 0 8)
  -- B label: A5.2 and A6.7 B, encoding T2.
  else if w.extractLsb' 11 5 = 0x1c#5 then some (.jump (w.extractLsb' 0 11))
  -- NOP: A5.2 hint instructions and A6.7 NOP, encoding T1. The other hints are not covered.
  else if w = 0xbf00#16 then some .nop
  else none

/-- A machine state, with the instruction position kept separately. -/
structure State where
  regs : Regs
  flags : Flags

/-- Store a value without changing any other register. -/
def write (r : Regs) (i : Reg) (v : Word) : Regs :=
  fun j => if j = i then v else r j

/-- Store a value as MOV and ADD do. A write to `sp`, r13, clears its lowest two bits (manual B1.4, the assignment
`R[n] = value`). -/
def put (r : Regs) (i : Reg) (v : Word) : Regs :=
  write r i (if i.val = 13 then v &&& 0xfffffffc#32 else v)

/-- Set N and Z from a result, preserving the other flags. -/
def nz (f : Flags) (v : Word) : Flags :=
  { f with n := v.getLsbD 31, z := v == 0#32 }

/-- Add or subtract, including the unsigned carry and signed overflow. -/
def arithmetic (f : Flags) (a b : Word) (subtract : Bool) : Word × Flags :=
  let result := if subtract then a - b else a + b
  let sa := a.getLsbD 31
  let sb := b.getLsbD 31
  let sr := result.getLsbD 31
  let carry := if subtract then !(a.ult b) else result.ult a
  let overflow := if subtract then (sa != sb) && (sr != sa)
                  else (sa == sb) && (sr != sa)
  (result, { nz f result with c := carry, v := overflow })

/-- Add with C coming in, as the manual's AddWithCarry does. The new C says that the unsigned sum did not
fit in 32 bits, and V that the signed sum did not. `a - b` is `a + ~~~b` with C set, so after a difference
C says that nothing was borrowed. -/
def addWithCarry (f : Flags) (a b : Word) : Word × Flags :=
  let result := a + b + BitVec.ofNat 32 f.c.toNat
  let carry := decide (2 ^ 32 ≤ a.toNat + b.toNat + f.c.toNat)
  let overflow := (a.getLsbD 31 == b.getLsbD 31) && (result.getLsbD 31 != a.getLsbD 31)
  (result, { nz f result with c := carry, v := overflow })

/-- The ways to shift. `signed` fills with the highest bit; `rotate` wraps bits around. -/
inductive Shift | left | right | signed | rotate
  deriving DecidableEq, Repr

/-- Shift by `n` bits. C gets the last bit shifted out; rotation gives C bit 31 of the result,
including at nonzero multiples of 32. An amount of 0 leaves C alone. -/
def shift (kind : Shift) (f : Flags) (value : Word) (n : Nat) : Word × Flags :=
  let result := match kind with
    | .left => value <<< n
    | .right => value >>> n
    | .signed => value.sshiftRight n
    | .rotate => value.rotateRight n
  let last := match kind with
    | .left => if n ≤ 32 then value.getLsbD (32 - n) else false
    | .right => if n ≤ 32 then value.getLsbD (n - 1) else false
    | .signed => value.getLsbD (min n 32 - 1)
    | .rotate => result.getLsbD 31
  (result, { nz f result with c := if n = 0 then f.c else last })

/-- The amount of a shift to the right by a constant: 0 means 32. -/
def rightAmount (amount : BitVec 5) : Nat := if amount = 0#5 then 32 else amount.toNat

/-- The amount of a shift by a register: only its lowest eight bits count. -/
def registerAmount (v : Word) : Nat := (v.extractLsb' 0 8).toNat

/-- Extend or reverse the bytes of `x`. In the reversals byte 0 is the lowest, and the leftmost of the joined
parts becomes the highest. -/
def ByteOp.eval (x : Word) : ByteOp → Word
  | .sxth => (x.extractLsb' 0 16).signExtend 32
  | .sxtb => (x.extractLsb' 0 8).signExtend 32
  | .uxth => (x.extractLsb' 0 16).setWidth 32
  | .uxtb => (x.extractLsb' 0 8).setWidth 32
  | .rev => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
  | .rev16 => x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 0 8 ++ x.extractLsb' 8 8
  | .revsh => (x.extractLsb' 0 8 ++ x.extractLsb' 8 8).signExtend 32

/-- Execute a decoded calculation, reading every input before writing the destination. `step` runs a load, a
branch and a return, which need more than the state. -/
def exec (s : State) : Instr → State
  | .adds d n m =>
    let (v, f) := arithmetic s.flags (s.regs (low n)) (s.regs (low m)) false
    ⟨write s.regs (low d) v, f⟩
  | .subs d n m =>
    let (v, f) := arithmetic s.flags (s.regs (low n)) (s.regs (low m)) true
    ⟨write s.regs (low d) v, f⟩
  | .movs d i =>
    let v := i.setWidth 32
    ⟨write s.regs (low d) v, nz s.flags v⟩
  | .ands d m =>
    let v := s.regs (low d) &&& s.regs (low m)
    ⟨write s.regs (low d) v, nz s.flags v⟩
  | .eors d m =>
    let v := s.regs (low d) ^^^ s.regs (low m)
    ⟨write s.regs (low d) v, nz s.flags v⟩
  | .orrs d m =>
    let v := s.regs (low d) ||| s.regs (low m)
    ⟨write s.regs (low d) v, nz s.flags v⟩
  | .bics d m =>
    let v := s.regs (low d) &&& ~~~(s.regs (low m))
    ⟨write s.regs (low d) v, nz s.flags v⟩
  | .mvns d m =>
    let v := ~~~(s.regs (low m))
    ⟨write s.regs (low d) v, nz s.flags v⟩
  | .lsls d m =>
    let (v, f) := shift .left s.flags (s.regs (low d)) (registerAmount (s.regs (low m)))
    ⟨write s.regs (low d) v, f⟩
  | .lsrs d m =>
    let (v, f) := shift .right s.flags (s.regs (low d)) (registerAmount (s.regs (low m)))
    ⟨write s.regs (low d) v, f⟩
  | .asrs d m =>
    let (v, f) := shift .signed s.flags (s.regs (low d)) (registerAmount (s.regs (low m)))
    ⟨write s.regs (low d) v, f⟩
  | .rors d m =>
    let (v, f) := shift .rotate s.flags (s.regs (low d)) (registerAmount (s.regs (low m)))
    ⟨write s.regs (low d) v, f⟩
  | .adcs d m =>
    let (v, f) := addWithCarry s.flags (s.regs (low d)) (s.regs (low m))
    ⟨write s.regs (low d) v, f⟩
  | .sbcs d m =>
    let (v, f) := addWithCarry s.flags (s.regs (low d)) (~~~(s.regs (low m)))
    ⟨write s.regs (low d) v, f⟩
  | .bytes op d m => ⟨write s.regs (low d) (op.eval (s.regs (low m))), s.flags⟩
  | .addsConst d n i =>
    let (v, f) := arithmetic s.flags (s.regs (low n)) (i.setWidth 32) false
    ⟨write s.regs (low d) v, f⟩
  | .subsConst d n i =>
    let (v, f) := arithmetic s.flags (s.regs (low n)) (i.setWidth 32) true
    ⟨write s.regs (low d) v, f⟩
  | .rsbs d n =>
    let (v, f) := arithmetic s.flags 0#32 (s.regs (low n)) true
    ⟨write s.regs (low d) v, f⟩
  | .lslsConst d m amount =>
    let (v, f) := shift .left s.flags (s.regs (low m)) amount.toNat
    ⟨write s.regs (low d) v, f⟩
  | .lsrsConst d m amount =>
    let (v, f) := shift .right s.flags (s.regs (low m)) (rightAmount amount)
    ⟨write s.regs (low d) v, f⟩
  | .asrsConst d m amount =>
    let (v, f) := shift .signed s.flags (s.regs (low m)) (rightAmount amount)
    ⟨write s.regs (low d) v, f⟩
  | .cmpConst n i => ⟨s.regs, (arithmetic s.flags (s.regs (low n)) (i.setWidth 32) true).2⟩
  | .cmp n m => ⟨s.regs, (arithmetic s.flags (s.regs n) (s.regs m) true).2⟩
  | .cmn n m => ⟨s.regs, (arithmetic s.flags (s.regs (low n)) (s.regs (low m)) false).2⟩
  | .tst n m => ⟨s.regs, nz s.flags (s.regs (low n) &&& s.regs (low m))⟩
  | .mov d m => ⟨put s.regs d (s.regs m), s.flags⟩
  | .add d m => ⟨put s.regs d (s.regs d + s.regs m), s.flags⟩
  | .nop => s
  | .ldrPc .. | .branch .. | .jump .. | .bx .. => s

/-- A return records its target and the entire final state. -/
structure Exit where
  target : Word
  state : State

inductive Next
  | at (index : Nat) (state : State)
  | exit (e : Exit)

/--
The word that `ldr Rt, [pc, #4 * offset]` at halfword `index` loads, if the code starts at a multiple of four and
holds both halves of the word (manual A6.7 LDR (literal)). The address is that of the instruction plus 4, rounded
down to a multiple of four, plus `4 * offset`. The lower halfword comes first, as on a chip that stores the lowest
byte of a number first.
-/
def literal (code : List (BitVec 16)) (index : Nat) (offset : BitVec 8) : Option Word :=
  let first := (2 * index + 4) / 4 * 2 + 2 * offset.toNat
  match code[first]?, code[first + 1]? with
  | some lower, some upper => some (upper ++ lower)
  | _, _ => none

/-- Whether an instruction of 32 bits begins with this halfword: its highest five bits are 11101, 11110 or 11111
(manual A5.1). -/
def wide (w : BitVec 16) : Bool := (0xe800#16).ule w

/-- Whether the halfword at this place is the second half of an instruction of 32 bits, if the code is read from
its start. -/
def secondHalf (code : List (BitVec 16)) : Nat → Bool
  | 0 => false
  | place + 1 => (code[place]?.any wide) && !secondHalf code place

/-- Where a branch at halfword `index` goes: its offset counts halfwords from the address of the branch plus 4
(manual A6.7 B). `none` if that is outside the code or in the middle of an instruction. -/
def target (code : List (BitVec 16)) (index : Nat) (offset : Int) : Option Nat :=
  let place := (index : Int) + 2 + offset
  if 0 ≤ place ∧ place.toNat < code.length ∧ !secondHalf code place.toNat then some place.toNat else none

/-- An even return address would fault, and is outside this model. Only with `aligned`, which says that the code
starts at a multiple of four, does a load of a word behind the code have a meaning. -/
def step (code : List (BitVec 16)) (aligned : Bool) (index : Nat) (s : State) : Option Next :=
  match code[index]?.bind decode with
  | none => none
  | some (.bx m) =>
    let address := s.regs m
    if address.getLsbD 0 then some (.exit ⟨address &&& 0xfffffffe#32, s⟩) else none
  | some (.branch c offset) =>
    if c.holds s.flags then (target code index offset.toInt).map fun place => .at place s
    else some (.at (index + 1) s)
  | some (.jump offset) => (target code index offset.toInt).map fun place => .at place s
  | some (.ldrPc t offset) =>
    if aligned then (literal code index offset).map fun v => .at (index + 1) ⟨write s.regs (low t) v, s.flags⟩
    else none
  | some i => some (.at (index + 1) (exec s i))

/-- A run returns only if each step is covered and it reaches a return. -/
inductive Returns (code : List (BitVec 16)) (aligned : Bool) (e : Exit) : Nat → State → Prop
  | ret {index : Nat} {s : State} (h : step code aligned index s = some (.exit e)) : Returns code aligned e index s
  | step {index : Nat} {s : State} {index' : Nat} {s' : State}
      (h : step code aligned index s = some (.at index' s')) (rest : Returns code aligned e index' s') :
      Returns code aligned e index s

/-- A run cannot have two different results. -/
theorem Returns.unique {code : List (BitVec 16)} {aligned : Bool} {a b : Exit} {index : Nat} {s : State}
    (ha : Returns code aligned a index s) (hb : Returns code aligned b index s) : a = b := by
  induction ha with
  | ret h =>
    cases hb with
    | ret h' => rw [h] at h'; cases h'; rfl
    | step h' _ => rw [h] at h'; cases h'
  | step h _ ih =>
    cases hb with
    | ret h' => rw [h] at h'; cases h'
    | step h' rest => rw [h] at h'; cases h'; exact ih rest

end Matchmark.Armv6M
