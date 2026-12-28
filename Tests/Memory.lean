/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32
import Tests.Suite

/-!
# Loads and stores in the model

The checks run single instructions, also at the limits of what the model covers. That a number that is
stored comes back is proved in `Matchmark/Prove/Memory.lean`.
-/

set_option autoImplicit false

namespace Tests.Memory

open Matchmark.RV32

/-- The bytes `80 ff 12 34` from address 0 on, and `aa` everywhere else. -/
def memory : Mem := fun a =>
  if a = 0#32 then 0x80#8 else if a = 1#32 then 0xff#8
  else if a = 2#32 then 0x12#8 else if a = 3#32 then 0x34#8 else 0xaa#8

/-- `x1` holds an address and `x2` a number to store. Every other register holds a number of its own. -/
def start (base : Word) : State :=
  ⟨fun i => if i = 1#5 then base else if i = 2#5 then 0x78563412#32 else 0x9000#32 + i.setWidth 32, memory⟩

/-- The load with this `funct3`: `op rd, offset(rs1)`. -/
def load (funct3 rd : Nat) (offset : Int := 0) (rs1 : Nat := 1) : Word :=
  .ofNat 32 (0x03 + rd * 2 ^ 7 + funct3 * 2 ^ 12 + rs1 * 2 ^ 15 + (offset % 4096).toNat * 2 ^ 20)

/-- The store with this `funct3`: `op rs2, offset(rs1)`. -/
def store (funct3 : Nat) (offset : Int := 0) (rs1 : Nat := 1) (rs2 : Nat := 2) : Word :=
  let o := (offset % 4096).toNat
  .ofNat 32 (0x23 + o % 32 * 2 ^ 7 + funct3 * 2 ^ 12 + rs1 * 2 ^ 15 + rs2 * 2 ^ 20 + o / 32 * 2 ^ 25)

def registers : List Reg := (List.range 32).map (BitVec.ofNat 5)

/-- The addresses from 8 bytes before address 0 to 8 bytes behind it. -/
def nearby : List Word := (List.range 17).map fun n => .ofNat 32 n - 8#32

/-- With `base` in `x1`, the instruction puts `value` into `rd` and changes nothing else. -/
def gets (word base : Word) (rd : Reg) (value : Word) : Bool :=
  match step [word] [⟨0#32, 4, false⟩] 0 (start base) with
  | some (.at 1 s) =>
    registers.all (fun i => read s.regs i == if i = rd then value else read (start base).regs i) &&
      nearby.all fun a => s.mem a == memory a
  | _ => false

/-- With `base` in `x1`, the instruction puts these bytes at address 0 and changes nothing else. -/
def puts (word base : Word) (bytes : List (BitVec 8)) : Bool :=
  match step [word] [⟨0#32, 4, true⟩] 0 (start base) with
  | some (.at 1 s) =>
    registers.all (fun i => read s.regs i == read (start base).regs i) &&
      nearby.all fun a => s.mem a == bytes[a.toNat]?.getD (memory a)
  | _ => false

/-- Whether the instruction may use the address in `x1` if the code may use these parts of memory. -/
def covered (word : Word) (parts : List Region) (base : Word) : Bool :=
  (step [word] parts 0 (start base)).isSome

def loads : Result := .all [
  check "lb takes a signed number" (gets (load 0 3) 0 3 0xffffff80),
  check "lb leaves a positive number alone" (gets (load 0 3 2) 0 3 0x12),
  check "lbu takes an unsigned number" (gets (load 4 3) 0 3 0x80),
  check "lh takes a signed number" (gets (load 1 3) 0 3 0xffffff80),
  check "lh leaves a positive number alone" (gets (load 1 3 2) 0 3 0x3412),
  check "lhu takes an unsigned number" (gets (load 5 3) 0 3 0xff80),
  check "lw reads the lowest byte first" (gets (load 2 3) 0 3 0x3412ff80),
  check "a load adds a negative offset" (gets (load 2 3 (-4)) 4 3 0x3412ff80),
  check "a load adds the smallest offset" (gets (load 0 3 (-2048)) 2048 3 0xffffff80),
  check "a load adds the largest offset" (gets (load 4 3 2047) (-2047) 3 0x80),
  check "a load can replace its own address" (gets (load 2 1) 0 1 0x3412ff80),
  check "a load from x0 starts at address 0" (gets (load 2 3 0 0) 99 3 0x3412ff80),
  check "a load into x0 changes nothing" (gets (load 2 0) 0 0 0),
  check "a number goes on behind the last address" (readMem memory 0xffffffff 2 == 0x80aa)]

def stores : Result := .all [
  check "sb writes one byte" (puts (store 0) 0 [0x12]),
  check "sh writes two bytes" (puts (store 1) 0 [0x12, 0x34]),
  check "sw writes four bytes" (puts (store 2) 0 [0x12, 0x34, 0x56, 0x78]),
  check "a store adds a negative offset" (puts (store 2 (-4)) 4 [0x12, 0x34, 0x56, 0x78]),
  check "a store adds the smallest offset" (puts (store 1 (-2048)) 2048 [0x12, 0x34]),
  check "a store adds the largest offset" (puts (store 0 2047) (-2047) [0x12]),
  check "a store at x0 starts at address 0" (puts (store 1 0 0) 99 [0x12, 0x34]),
  check "a store of x0 writes zeros" (puts (store 2 0 1 0) 0 [0, 0, 0, 0]),
  check "a number goes on behind the last address"
    ((writeMem memory 0xffffffff 0x1234 2) 0xffffffff == 0x34 && (writeMem memory 0xffffffff 0x1234 2) 0 == 0x12)]

def limits : Result := .all [
  check "no part" (!covered (load 0 3) [] 0),
  check "a load into x0 needs a part too" (!covered (load 0 0) [] 0),
  check "a part of no bytes" (!covered (load 0 3) [⟨0, 0, true⟩] 0),
  check "the last byte of a part" (covered (load 0 3) [⟨0, 4, false⟩] 3),
  check "the byte behind a part" (!covered (load 0 3) [⟨0, 4, false⟩] 4),
  check "the byte before a part" (!covered (load 0 3) [⟨4, 4, false⟩] 3),
  check "only half inside" (!covered (load 2 3) [⟨0, 3, false⟩] 0),
  check "two parts next to each other" (!covered (load 2 3) [⟨0, 2, false⟩, ⟨2, 2, false⟩] 0),
  check "a write to a part that may only be read" (!covered (store 0) [⟨0, 4, false⟩] 0),
  check "a write where another part may be written" (covered (store 2) [⟨0, 4, false⟩, ⟨0, 4, true⟩] 0),
  check "a part that goes on behind the last address" (covered (load 1 3) [⟨0xffffffff, 3, false⟩] 0),
  check "a byte at an odd address" (covered (load 0 3) [⟨0, 8, false⟩] 1 && covered (store 0) [⟨0, 8, true⟩] 1),
  check "two bytes at an odd address"
    (!covered (load 1 3) [⟨0, 8, false⟩] 1 && !covered (load 5 3) [⟨0, 8, false⟩] 1 &&
      !covered (store 1) [⟨0, 8, true⟩] 1),
  check "four bytes at an address that is not a multiple of four"
    (!covered (load 2 3) [⟨0, 8, false⟩] 2 && !covered (store 2) [⟨0, 8, true⟩] 2)]

def checks : Result := .all [loads, stores, limits]

def suite : Suite where
  name := "loads and stores"
  run _ := pure checks

end Tests.Memory
