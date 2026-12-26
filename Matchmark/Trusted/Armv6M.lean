/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-! Armv6-M registers, flags, and the first six instruction encodings.

Source: Armv6-M Architecture Reference Manual, DDI 0419E, sections A5.1, A5.2 and A6.7:
https://developer.arm.com/documentation/ddi0419/latest
Anything outside these encodings is not covered.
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

/-- The encodings below use only r0 through r7. -/
abbrev LowReg := BitVec 3

inductive Instr
  | adds (rd rn rm : LowReg)
  | subs (rd rn rm : LowReg)
  | movs (rd : LowReg) (value : BitVec 8)
  | ands (rd rm : LowReg)
  | lsrs (rd rm : LowReg)
  | bxLr
  deriving DecidableEq, Repr

/-- Reads one halfword. `none` means the encoding is not covered. -/
def decode (w : BitVec 16) : Option Instr :=
  let rd := w.extractLsb' 0 3
  let rn := w.extractLsb' 3 3
  let rm := w.extractLsb' 6 3
  -- ADDS Rd, Rn, Rm: A5.2 and A6.7 ADD (register), encoding T1.
  if w.extractLsb' 9 7 = 0x0c#7 then some (.adds rd rn rm)
  -- SUBS Rd, Rn, Rm: A5.2 and A6.7 SUB (register), encoding T1.
  else if w.extractLsb' 9 7 = 0x0d#7 then some (.subs rd rn rm)
  -- MOVS Rd, #imm8: A5.2 and A6.7 MOV (immediate), encoding T1.
  else if w.extractLsb' 11 5 = 0x04#5 then
    some (.movs (w.extractLsb' 8 3) (w.extractLsb' 0 8))
  -- ANDS Rdn, Rm: A5.2 and A6.7 AND (register), encoding T1.
  else if w.extractLsb' 6 10 = 0x100#10 then some (.ands rd rn)
  -- LSRS Rdn, Rm: A5.2 and A6.7 LSR (register), encoding T1.
  else if w.extractLsb' 6 10 = 0x103#10 then some (.lsrs rd rn)
  -- BX LR: A5.2 and A6.7 BX, encoding T1, restricted to r14.
  else if w = 0x4770#16 then some .bxLr
  else none

end Matchmark.Armv6M
