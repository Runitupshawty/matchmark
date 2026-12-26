/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32
import Tests.Suite

/-! Direct checks of memory access and the boundaries of the model. -/
namespace Tests.Memory
open Matchmark.RV32

def memory : Mem := fun a => if a = 0#32 then 0x80#8 else if a = 1#32 then 0xff#8
  else if a = 2#32 then 0x12#8 else if a = 3#32 then 0x34#8 else 0xaa#8

def initial (address : Word) : State := ⟨write (write (write (fun _ => 0) 0 99) 1 address) 2 0x78563412#32, memory⟩
def part (base : Word) (size : Nat) (writable : Bool) : Region := ⟨base, size, writable⟩
def loadWord (f rd : Nat) : Word := .ofNat 32 (0x03 + rd * 128 + f * 4096 + 1 * 32768)
def storeWord (f : Nat) : Word := .ofNat 32 (0x23 + f * 4096 + 1 * 32768 + 2 * 1048576)

def loadIs (f : Nat) (expected : Word) : Bool :=
  match step [loadWord f 3] [part 0 4 false] 0 (initial 0) with
  | some (.at 1 s) => read s.regs 3 == expected
  | _ => false

def storeIs (f : Nat) (count : Nat) : Bool :=
  match step [storeWord f] [part 0 4 true] 0 (initial 0) with
  | some (.at 1 s) =>
    (List.range count).all (fun i => s.mem (.ofNat 32 i) == (0x78563412#32 >>> (8 * i)).setWidth 8) &&
    s.mem (.ofNat 32 count) == memory (.ofNat 32 count)
  | _ => false

def covered (word : Word) (parts : List Region) (address : Word) : Bool :=
  (step [word] parts 0 (initial address)).isSome

def checks : Result := .all [
  check "lb sign extends" (loadIs 0 0xffffff80),
  check "lbu zero extends" (loadIs 4 0x80),
  check "lh sign extends" (loadIs 1 0xffffff80),
  check "lhu zero extends" (loadIs 5 0xff80),
  check "lw reads lowest byte first" (loadIs 2 0x3412ff80),
  check "sb writes one byte" (storeIs 0 1),
  check "sh writes two bytes" (storeIs 1 2),
  check "sw writes four bytes" (storeIs 2 4),
  check "outside" (!covered (loadWord 0 3) [part 0 4 false] 4),
  check "partially inside" (!covered (loadWord 2 3) [part 0 3 false] 0),
  check "touching parts" (!covered (loadWord 2 3) [part 0 2 false, part 2 2 false] 0),
  check "read only" (!covered (storeWord 0) [part 0 4 false] 0),
  check "unaligned" (!covered (loadWord 1 3) [part 0 4 false] 1),
  check "zero size" (!covered (loadWord 0 3) [part 0 0 true] 0),
  check "overlap with writable part" (covered (storeWord 2) [part 0 4 false, part 0 4 true] 0),
  check "read wraps at 2^32" (readMem memory 0xffffffff#32 2 == 0x80aa#32),
  check "write wraps at 2^32" ((writeMem memory 0xffffffff#32 0x1234#32 2) 0 == 0x12#8),
  check "wrapping region" (covered (loadWord 1 3) [part 0xffffffff 3 false] 0),
  check "load x0 still needs access" (!covered (loadWord 0 0) [] 0),
  check "load x0 preserves backing registers" (match step [loadWord 0 0] [part 0 1 false] 0 (initial 0) with
    | some (.at _ s) => s.regs 0 == (initial 0).regs 0
    | _ => false)]

def suite : Suite := ⟨"memory", pure checks⟩
end Tests.Memory
