/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Armv6M
import Tests.Suite

set_option autoImplicit false
namespace Tests.ArmStep
open Matchmark.Armv6M

def initial (a b lr : Word) (f : Flags) : State :=
  ⟨fun r => if r.val = 0 then a else if r.val = 1 then b
    else if r.val = 14 then lr else 0x12345678#32, f⟩

def flags (n z c v : Bool) : Flags := ⟨n, z, c, v⟩

def calculation (label : String) (code : BitVec 16) (a b : Word) (f : Flags)
    (expected : Word) (ef : Flags) : Result :=
  let s := initial a b 1#32 f
  match step [code] false 0 s with
  | some (.at 1 t) => check label (t.regs ⟨0, by decide⟩ == expected && t.flags == ef &&
      t.regs ⟨2, by decide⟩ == 0x12345678#32 && t.regs ⟨1, by decide⟩ == b)
  | _ => check label false

/-- A state where every register holds a different value, with the two lowest bits of `sp` not both zero. -/
def distinct (f : Flags) : State := ⟨fun r => 0x9e3779b9#32 * BitVec.ofNat 32 (r.val + 1), f⟩

/-- One instruction changes the registers in `changes` and nothing else, the flags included. -/
def moved (label : String) (code : BitVec 16) (changes : List (Nat × Word)) : Result :=
  let s := distinct ⟨true, false, true, false⟩
  match step [code] false 0 s with
  | some (.at 1 t) => check label (t.flags == s.flags &&
      (List.finRange 15).all fun i => t.regs i == (changes.lookup i.val).getD (s.regs i))
  | _ => check label false

/-- A load at halfword `index` of `code`, which starts at a multiple of four, writes `expected` into register `t`
and changes nothing else, the flags included. `none` says that it is not covered. -/
def loads (label : String) (code : List (BitVec 16)) (index : Nat) (t : Nat) (expected : Option Word) : Result :=
  let s := distinct ⟨true, false, true, false⟩
  match step code true index s, expected with
  | some (.at next u), some v => check label (next == index + 1 && u.flags == s.flags &&
      (List.finRange 15).all fun i => u.regs i == if i.val = t then v else s.regs i)
  | none, none => check label true
  | _, _ => check label false

/-- A step at `index` of `code` goes to `expected` and changes nothing. `none` says that it is not covered. -/
def goes (label : String) (code : List (BitVec 16)) (index : Nat) (f : Flags) (expected : Option Nat) : Result :=
  let s := distinct f
  match step code false index s, expected with
  | some (.at next u), some place => check label (next == place && u.flags == f &&
      (List.finRange 15).all fun i => u.regs i == s.regs i)
  | none, none => check label true
  | _, _ => check label false

/-- The 16 combinations of flags: N is bit 3 of the number, Z bit 2, C bit 1 and V bit 0. -/
def combination (n : Nat) : Flags := flags (n / 8 % 2 == 1) (n / 4 % 2 == 1) (n / 2 % 2 == 1) (n % 2 == 1)

/-- Each branch with a condition, with offset 2, and the combinations of flags for which it is taken. They are
written out from table A6-1 of the manual. -/
def conditions : List (String × BitVec 16 × List Nat) := [
  ("beq", 0xd002, [4, 5, 6, 7, 12, 13, 14, 15]),
  ("bne", 0xd102, [0, 1, 2, 3, 8, 9, 10, 11]),
  ("bcs", 0xd202, [2, 3, 6, 7, 10, 11, 14, 15]),
  ("bcc", 0xd302, [0, 1, 4, 5, 8, 9, 12, 13]),
  ("bmi", 0xd402, [8, 9, 10, 11, 12, 13, 14, 15]),
  ("bpl", 0xd502, [0, 1, 2, 3, 4, 5, 6, 7]),
  ("bvs", 0xd602, [1, 3, 5, 7, 9, 11, 13, 15]),
  ("bvc", 0xd702, [0, 2, 4, 6, 8, 10, 12, 14]),
  ("bhi", 0xd802, [2, 3, 10, 11]),
  ("bls", 0xd902, [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15]),
  ("bge", 0xda02, [0, 2, 4, 6, 9, 11, 13, 15]),
  ("blt", 0xdb02, [1, 3, 5, 7, 8, 10, 12, 14]),
  ("bgt", 0xdc02, [0, 2, 9, 11]),
  ("ble", 0xdd02, [1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15])]

/-- `count` times `nop`. -/
def nops (count : Nat) : List (BitVec 16) := .replicate count 0xbf00

/-- `bx` to the register with this number returns to the value with its lowest bit cleared if the value is odd,
and is not covered if it is even. -/
def returns (m : Nat) (value : Word) : Result :=
  let s := distinct (combination 10)
  let s : State := ⟨fun r => if r.val = m then value else s.regs r, s.flags⟩
  check s!"bx to register {m} with {value}" <|
    match step [0x4700 ||| BitVec.ofNat 16 (8 * m)] false 0 s with
    | some (.exit e) => value.getLsbD 0 && e.target == value - 1 && e.state.flags == s.flags &&
        (List.finRange 15).all fun i => e.state.regs i == s.regs i
    | none => !value.getLsbD 0
    | _ => false

/-- Branches and returns through a register. -/
def branches : List Result :=
  (conditions.flatMap fun (name, w, taken) => (List.range 16).map fun n =>
    goes s!"{name} with flags {n}" (w :: nops 6) 0 (combination n) (some (if taken.contains n then 4 else 1))) ++
  [ goes "b forwards" (0xe002 :: nops 6) 0 (combination 0) (some 4),
    goes "b to the next instruction" (0xe7ff :: nops 6) 0 (combination 0) (some 1),
    goes "b over one instruction" (0xe000 :: nops 6) 0 (combination 0) (some 2),
    goes "b to itself" (nops 3 ++ [0xe7fe]) 3 (combination 0) (some 3),
    goes "beq to itself" (nops 3 ++ [0xd0fe]) 3 (combination 4) (some 3),
    goes "b back to the first instruction" (nops 3 ++ [0xe7fb]) 3 (combination 0) (some 0),
    goes "beq back to the first instruction" (nops 3 ++ [0xd0fb]) 3 (combination 4) (some 0),
    goes "b before the first instruction" (nops 3 ++ [0xe7fa]) 3 (combination 0) none,
    goes "beq before the first instruction" (nops 3 ++ [0xd0fa]) 3 (combination 4) none,
    goes "beq before the first instruction, not taken" (nops 3 ++ [0xd0fa] ++ nops 1) 3 (combination 0) (some 4),
    goes "b to the last instruction" (0xe002 :: nops 4) 0 (combination 0) (some 4),
    goes "beq to the last instruction" (0xd002 :: nops 4) 0 (combination 4) (some 4),
    goes "b to the place just behind the list" (0xe002 :: nops 3) 0 (combination 0) none,
    goes "beq to the place just behind the list" (0xd002 :: nops 3) 0 (combination 4) none,
    goes "beq to the place just behind the list, not taken" (0xd002 :: nops 3) 0 (combination 0) (some 1),
    goes "beq as the last instruction, not taken" [0xd0fe] 0 (combination 0) (some 1),
    goes "the largest offset of beq" (0xd07f :: nops 129) 0 (combination 4) (some 129),
    goes "the largest offset of beq, one instruction less" (0xd07f :: nops 128) 0 (combination 4) none,
    goes "the smallest offset of beq" (nops 126 ++ [0xd080]) 126 (combination 4) (some 0),
    goes "the smallest offset of beq, one instruction earlier" (nops 125 ++ [0xd080]) 125 (combination 4) none,
    goes "the largest offset of b" (0xe3ff :: nops 1025) 0 (combination 0) (some 1025),
    goes "the largest offset of b, one instruction less" (0xe3ff :: nops 1024) 0 (combination 0) none,
    goes "the smallest offset of b" (nops 1022 ++ [0xe400]) 1022 (combination 0) (some 0),
    goes "the smallest offset of b, one instruction earlier" (nops 1021 ++ [0xe400]) 1021 (combination 0) none,
    -- `f000 f802` is `bl`; its second half alone would be the first half of another one
    goes "b to a bl" [0xe000, 0xbf00, 0xf000, 0xf802, 0x4770] 0 (combination 0) (some 2),
    goes "b into the second half of a bl" [0xe001, 0xbf00, 0xf000, 0xf802, 0x4770] 0 (combination 0) none,
    goes "b behind a bl" [0xe002, 0xbf00, 0xf000, 0xf802, 0x4770] 0 (combination 0) (some 4),
    -- the second half of this `bl`, `d002`, reads as `beq`
    goes "b into a second half that reads as a branch" [0xe001, 0xbf00, 0xf000, 0xd002, 0x4770] 0 (combination 0)
      none,
    goes "beq into the second half of a bl" [0xd001, 0xbf00, 0xf000, 0xd002, 0x4770] 0 (combination 4) none,
    goes "b into the second of two bl" [0xe002, 0xf000, 0xf802, 0xf000, 0xf802] 0 (combination 0) none,
    goes "b to the second of two bl" [0xe001, 0xf000, 0xf802, 0xf000, 0xf802] 0 (combination 0) (some 3),
    -- `e800` to `efff` also begin instructions of 32 bits, `e7ff` does not
    goes "b behind a halfword e800" [0xe000, 0xe800, 0xbf00] 0 (combination 0) none,
    goes "b behind a halfword e7ff" [0xe000, 0xe7ff, 0xbf00] 0 (combination 0) (some 2) ] ++
  ((List.range 15).flatMap fun m => [returns m 0x00000101#32, returns m 0x00000100#32,
    returns m 0xffffffff#32, returns m 0x00000003#32, returns m 0x00000002#32]) ++
  [ check "udf is not covered" ((decode 0xde00#16).isNone),
    check "svc is not covered" ((decode 0xdf00#16).isNone),
    check "bx pc is not covered" ((decode 0x4778#16).isNone),
    check "bx r15 with a low bit set is not covered" ((decode 0x4779#16).isNone),
    check "bx lr with a low bit set is not covered" ((decode 0x4771#16).isNone),
    check "bx r3 with a low bit set is not covered" ((decode 0x471c#16).isNone),
    check "blx r3 is not covered" ((decode 0x4798#16).isNone),
    check "bl is not covered" ((decode 0xf000#16).isNone) ]

/-- The words behind `bx lr` in the code that the load tests use. -/
def behind : List (BitVec 16) := [0x4770#16, 0x5678#16, 0x1234#16, 0xcdef#16, 0x89ab#16]

-- Neither a missing instruction nor a calculation without a return can finish a run.
example (e : Exit) (s : State) : ¬ Returns [] false e 0 s := by
  intro h
  cases h with
  | ret h => simp [step] at h
  | step h _ => simp [step] at h

example (e : Exit) (s : State) : ¬ Returns [0x2000#16] false e 0 s := by
  intro h
  cases h with
  | ret h => simp [step, decode] at h
  | step h rest =>
    simp [step, decode] at h
    rcases h with ⟨rfl, rfl⟩
    cases rest with
    | ret h => simp [step] at h
    | step h _ => simp [step] at h

def suite : Suite where
  name := "Arm instruction steps"
  run _ := do
    let f := flags true false true true
    let tests := [
      calculation "add zero and zero" 0x1840#16 0#32 0#32 f 0#32 (flags false true false false),
      calculation "subtract zero and zero" 0x1a40#16 0#32 0#32 f 0#32 (flags false true true false),
      calculation "add unsigned carry and zero" 0x1840#16 0xffffffff#32 1#32 f 0#32 (flags false true true false),
      calculation "add signed overflow" 0x1840#16 0x7fffffff#32 1#32 f 0x80000000#32 (flags true false false true),
      calculation "add negative overflow" 0x1840#16 0x80000000#32 0x80000000#32 f 0#32 (flags false true true true),
      calculation "subtract borrow" 0x1a40#16 0#32 1#32 f 0xffffffff#32 (flags true false false false),
      calculation "subtract signed overflow" 0x1a40#16 0x80000000#32 1#32 f 0x7fffffff#32 (flags false false true true),
      calculation "subtract equal" 0x1a40#16 1#32 1#32 f 0#32 (flags false true true false),
      calculation "subtract other signed overflow" 0x1a40#16 0x7fffffff#32 0xffffffff#32 f 0x80000000#32 (flags true false false true),
      calculation "mov preserves carry and overflow" 0x2000#16 8#32 3#32 f 0#32 (flags false true true true),
      calculation "and preserves carry and overflow" 0x4008#16 0x80000001#32 0x80000000#32 f 0x80000000#32 (flags true false true true),
      calculation "shift 0 preserves carry" 0x40c8#16 0x80000001#32 0#32 f 0x80000001#32 (flags true false true true),
      calculation "shift 0 preserves clear carry" 0x40c8#16 0x80000001#32 0#32 (flags false true false false) 0x80000001#32 (flags true false false false),
      calculation "mov preserves clear flags" 0x2001#16 8#32 3#32 (flags true true false false) 1#32 (flags false false false false),
      calculation "and preserves clear flags" 0x4008#16 1#32 0#32 (flags true false false false) 0#32 (flags false true false false),
      calculation "shift 1" 0x40c8#16 0x80000001#32 1#32 f 0x40000000#32 (flags false false true true),
      calculation "shift 31" 0x40c8#16 0x80000001#32 31#32 f 1#32 (flags false false false true),
      calculation "shift 32" 0x40c8#16 0x80000001#32 32#32 f 0#32 (flags false true true true),
      calculation "shift 33" 0x40c8#16 0x80000001#32 33#32 f 0#32 (flags false true false true),
      calculation "shift 255" 0x40c8#16 0x80000001#32 255#32 f 0#32 (flags false true false true),
      calculation "shift 256" 0x40c8#16 0x80000001#32 256#32 f 0x80000001#32 (flags true false true true),
      calculation "lsls register 0 80000001 carry true" 0x4088#16
        0x80000001#32 0#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "lsls register 0 80000001 carry false" 0x4088#16
        0x80000001#32 0#32 (flags false false false true) 0x80000001#32
        (flags true false false true),
      calculation "lsls register 1 80000001 carry true" 0x4088#16
        0x80000001#32 1#32 (flags false false true true) 0x00000002#32
        (flags false false true true),
      calculation "lsls register 31 80000001 carry true" 0x4088#16
        0x80000001#32 31#32 (flags false false true true) 0x80000000#32
        (flags true false false true),
      calculation "lsls register 32 80000001 carry true" 0x4088#16
        0x80000001#32 32#32 (flags false false true true) 0x00000000#32
        (flags false true true true),
      calculation "lsls register 33 80000001 carry true" 0x4088#16
        0x80000001#32 33#32 (flags false false true true) 0x00000000#32
        (flags false true false true),
      calculation "lsls register 255 80000001 carry true" 0x4088#16
        0x80000001#32 255#32 (flags false false true true) 0x00000000#32
        (flags false true false true),
      calculation "lsls register 256 80000001 carry true" 0x4088#16
        0x80000001#32 256#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "asrs register 0 80000001 carry true" 0x4108#16
        0x80000001#32 0#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "asrs register 0 80000001 carry false" 0x4108#16
        0x80000001#32 0#32 (flags false false false true) 0x80000001#32
        (flags true false false true),
      calculation "asrs register 1 80000001 carry true" 0x4108#16
        0x80000001#32 1#32 (flags false false true true) 0xc0000000#32
        (flags true false true true),
      calculation "asrs register 31 80000001 carry true" 0x4108#16
        0x80000001#32 31#32 (flags false false true true) 0xffffffff#32
        (flags true false false true),
      calculation "asrs register 32 80000001 carry true" 0x4108#16
        0x80000001#32 32#32 (flags false false true true) 0xffffffff#32
        (flags true false true true),
      calculation "asrs register 32 7fffffff carry true" 0x4108#16
        0x7fffffff#32 32#32 (flags false false true true) 0x00000000#32
        (flags false true false true),
      calculation "asrs register 33 80000001 carry true" 0x4108#16
        0x80000001#32 33#32 (flags false false true true) 0xffffffff#32
        (flags true false true true),
      calculation "asrs register 33 7fffffff carry true" 0x4108#16
        0x7fffffff#32 33#32 (flags false false true true) 0x00000000#32
        (flags false true false true),
      calculation "asrs register 255 80000001 carry true" 0x4108#16
        0x80000001#32 255#32 (flags false false true true) 0xffffffff#32
        (flags true false true true),
      calculation "asrs register 256 80000001 carry true" 0x4108#16
        0x80000001#32 256#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "rors register 0 80000001 carry true" 0x41c8#16
        0x80000001#32 0#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "rors register 0 80000001 carry false" 0x41c8#16
        0x80000001#32 0#32 (flags false false false true) 0x80000001#32
        (flags true false false true),
      calculation "rors register 1 80000001 carry true" 0x41c8#16
        0x80000001#32 1#32 (flags false false true true) 0xc0000000#32
        (flags true false true true),
      calculation "rors register 31 80000001 carry true" 0x41c8#16
        0x80000001#32 31#32 (flags false false true true) 0x00000003#32
        (flags false false false true),
      calculation "rors register 32 80000001 carry true" 0x41c8#16
        0x80000001#32 32#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "rors register 33 80000001 carry true" 0x41c8#16
        0x80000001#32 33#32 (flags false false true true) 0xc0000000#32
        (flags true false true true),
      calculation "rors register 255 80000001 carry true" 0x41c8#16
        0x80000001#32 255#32 (flags false false true true) 0x00000003#32
        (flags false false false true),
      calculation "rors register 256 80000001 carry true" 0x41c8#16
        0x80000001#32 256#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "rors register 64 80000001 carry true" 0x41c8#16
        0x80000001#32 64#32 (flags false false true true) 0x80000001#32
        (flags true false true true),
      calculation "lsls zero carry set" 0x0008#16 0#32 0x80000001#32 f 0x80000001#32 (flags true false true true),
      calculation "lsls zero carry clear" 0x0008#16 0#32 1#32 (flags false false false false) 1#32
        (flags false false false false),
      calculation "lsls one" 0x0048#16 0#32 0x80000001#32 f 2#32 (flags false false true true),
      calculation "lsls 31" 0x07c8#16 0#32 3#32 f 0x80000000#32 (flags true false true true),
      calculation "lsrs one" 0x0848#16 0#32 0x80000001#32 f 0x40000000#32 (flags false false true true),
      calculation "lsrs 32" 0x0808#16 0#32 0x80000001#32 f 0#32 (flags false true true true),
      calculation "asrs one negative" 0x1048#16 0#32 0x80000001#32 f 0xc0000000#32 (flags true false true true),
      calculation "asrs 31 negative" 0x17c8#16 0#32 0x80000001#32 f 0xffffffff#32 (flags true false false true),
      calculation "asrs 32 negative" 0x1008#16 0#32 0x80000001#32 f 0xffffffff#32 (flags true false true true),
      calculation "asrs one positive" 0x1048#16 0#32 1#32 f 0#32 (flags false true true true),
      calculation "asrs 31 positive" 0x17c8#16 0#32 0x40000000#32 f 0#32 (flags false true true true),
      calculation "asrs 32 positive" 0x1008#16 0#32 0x7fffffff#32 f 0#32 (flags false true false true),
      calculation "adcs zero with C" 0x4148#16 0#32 0#32 f 1#32 (flags false false false false),
      calculation "adcs zero without C" 0x4148#16 0#32 0#32 (flags false false false true) 0#32 (flags false true false false),
      calculation "adcs carry out" 0x4148#16 0xffffffff#32 0#32 f 0#32 (flags false true true false),
      calculation "adcs all ones" 0x4148#16 0xffffffff#32 0xffffffff#32 f 0xffffffff#32 (flags true false true false),
      calculation "adcs overflow from the carry" 0x4148#16 0x7fffffff#32 0#32 f 0x80000000#32 (flags true false false true),
      calculation "adcs two smallest" 0x4148#16 0x80000000#32 0x80000000#32 (flags false false false false) 0#32 (flags false true true true),
      calculation "adcs no overflow" 0x4148#16 0x80000000#32 0x7fffffff#32 f 0#32 (flags false true true false),
      calculation "sbcs equal with C" 0x4188#16 5#32 5#32 f 0#32 (flags false true true false),
      calculation "sbcs equal without C" 0x4188#16 5#32 5#32 (flags false false false false) 0xffffffff#32 (flags true false false false),
      calculation "sbcs borrow of all ones" 0x4188#16 0#32 0xffffffff#32 (flags false false false false) 0#32 (flags false true false false),
      calculation "sbcs overflow from the borrow" 0x4188#16 0x80000000#32 0#32 (flags false false false false) 0x7fffffff#32 (flags false false true true),
      calculation "sbcs overflow" 0x4188#16 0x7fffffff#32 0xffffffff#32 f 0x80000000#32 (flags true false false true),
      calculation "cmp equal" 0x4288#16 5#32 5#32 f 5#32 (flags false true true false),
      calculation "cmp borrow" 0x4288#16 0#32 1#32 f 0#32 (flags true false false false),
      calculation "cmp overflow" 0x4288#16 0x80000000#32 1#32 f 0x80000000#32 (flags false false true true),
      calculation "cmp constant" 0x2805#16 5#32 0#32 f 5#32 (flags false true true false),
      calculation "cmn carry" 0x42c8#16 0xffffffff#32 1#32 f 0xffffffff#32 (flags false true true false),
      calculation "cmn overflow" 0x42c8#16 0x7fffffff#32 1#32 f 0x7fffffff#32 (flags true false false true),
      calculation "tst zero" 0x4208#16 1#32 2#32 f 1#32 (flags false true true true),
      calculation "tst negative" 0x4208#16 0x80000000#32 0xffffffff#32 f 0x80000000#32 (flags true false true true),
      calculation "cmp high" 0x4588#16 7#32 0x12345678#32 f 7#32 (flags false true true false),
      check "cmp two low registers T2 is reserved" ((decode 0x4508#16).isNone),
      check "cmp PC as first register is reserved" ((decode 0x4587#16).isNone),
      check "cmp PC as second register is reserved" ((decode 0x4578#16).isNone),
      calculation "sxth of a negative halfword" 0xb208#16 0#32 0x12348000#32 f 0xffff8000#32 f,
      calculation "sxth of a positive halfword" 0xb208#16 0#32 0xffff7fff#32 f 0x00007fff#32 f,
      calculation "sxtb of a negative byte" 0xb248#16 0#32 0x12345680#32 f 0xffffff80#32 f,
      calculation "sxtb of a positive byte" 0xb248#16 0#32 0xffffff7f#32 f 0x0000007f#32 f,
      calculation "uxth" 0xb288#16 0#32 0x89abcdef#32 f 0x0000cdef#32 f,
      calculation "uxtb" 0xb2c8#16 0#32 0x89abcdef#32 f 0x000000ef#32 f,
      calculation "uxtb of its own register" 0xb2c0#16 0x89abcdef#32 3#32 f 0x000000ef#32 f,
      calculation "rev" 0xba08#16 0#32 0x01020384#32 f 0x84030201#32 f,
      calculation "rev of its own register" 0xba00#16 0x01020384#32 3#32 f 0x84030201#32 f,
      calculation "rev16" 0xba48#16 0#32 0x01020384#32 f 0x02018403#32 f,
      calculation "revsh of a negative result" 0xbac8#16 0#32 0x12340180#32 f 0xffff8001#32 f,
      calculation "revsh of a positive result" 0xbac8#16 0#32 0xffff8001#32 f 0x00000180#32 f,
      calculation "byte instructions keep clear flags" 0xb248#16 0#32 0#32 (flags false false false false) 0#32
        (flags false false false false),
      check "0xba80 is not an instruction" ((decode 0xba80#16).isNone),
      calculation "destination is second add input" 0x1808#16 5#32 7#32 f 12#32 (flags false false false false),
      calculation "shift destination is amount" 0x40c0#16 1#32 7#32 f 0#32 (flags false true true true),
      moved "mov r0, r8" 0x4640#16 [(0, 0x8ff34781#32)],
      moved "mov r8, r1" 0x4688#16 [(8, 0x3c6ef372#32)],
      moved "mov lr, r12" 0x46e6#16 [(14, 0x08d12e65#32)],
      moved "mov r7, sp" 0x466f#16 [(7, 0xa708a81e#32)],
      moved "mov sp, r0 clears the two lowest bits" 0x4685#16 [(13, 0x9e3779b8#32)],
      moved "mov r1, r2" 0x4611#16 [(1, 0xdaa66d2b#32)],
      moved "add r10, r10" 0x44d2#16 [(10, 0x98c475e6#32)],
      moved "add sp, lr clears the two lowest bits" 0x44f5#16 [(13, 0xec48c9f4#32)],
      moved "add r5, sp" 0x446d#16 [(5, 0x5c558274#32)],
      moved "add r0, r1" 0x4408#16 [(0, 0xdaa66d2b#32)],
      moved "add r8, sp" 0x44e8#16 [(8, 0x36fbef9f#32)],
      moved "add sp, sp" 0x44ed#16 [(13, 0x4e11503c#32)],
      moved "nop" 0xbf00#16 [],
      moved "mov r8, r8" 0x46c0#16 [],
      check "mov r0, pc is not covered" ((decode 0x4678#16).isNone),
      check "mov pc, lr is not covered" ((decode 0x46f7#16).isNone),
      check "mov pc, r0 is not covered" ((decode 0x4687#16).isNone),
      check "add r0, pc is not covered" ((decode 0x4478#16).isNone),
      check "add pc, r0 is not covered" ((decode 0x4487#16).isNone),
      check "add pc, pc is not covered" ((decode 0x44ff#16).isNone),
      check "yield is not covered" ((decode 0xbf10#16).isNone),
      check "sev is not covered" ((decode 0xbf40#16).isNone),
      check "an unallocated hint is not covered" ((decode 0xbf50#16).isNone),
      check "it is not covered" ((decode 0xbf01#16).isNone),
      check "odd lr returns with cleared bit and unchanged state" (match step [0x4770#16] false 0 (initial 2#32 3#32 0x101#32 f) with
        | some (.exit e) => e.target == 0x100#32 && e.state.flags == f && e.state.regs ⟨0, by decide⟩ == 2#32
        | _ => false),
      check "even lr does not return" (match step [0x4770#16] false 0 (initial 2#32 3#32 0x100#32 f) with | none => true | _ => false),
      check "unknown instruction is not covered" (match step [0xde00#16] false 0 (initial 0#32 0#32 1#32 f) with | none => true | _ => false),
      check "past end is not covered" (match step [] false 0 (initial 0#32 0#32 1#32 f) with | none => true | _ => false),
      -- `ldr r0, [pc, #0]` at 0 reads halfwords 2 and 3, and so does the same instruction at 1
      loads "ldr r0, [pc, #0] at a multiple of four" (0x4800#16 :: behind) 0 0 (some 0x12345678#32),
      loads "ldr r0, [pc, #0] two bytes behind one" ([0xbf00#16, 0x4800#16] ++ behind) 1 0 (some 0x56784770#32),
      loads "ldr r0, [pc, #0] behind a whole word" ([0xbf00#16, 0xbf00#16, 0x4800#16] ++ behind) 2 0 (some 0x12345678#32),
      loads "ldr r7, [pc, #4] reads the next word" (0x4f01#16 :: behind) 0 7 (some 0x89abcdef#32),
      loads "ldr r3, [pc, #4] two bytes behind one" ([0xbf00#16, 0x4b01#16] ++ behind) 1 3 (some 0xcdef1234#32),
      loads "the last word of the list" (0x4a01#16 :: behind) 0 2 (some 0x89abcdef#32),
      loads "a word partly behind the list" (0x4a01#16 :: behind.dropLast) 0 2 none,
      loads "a word wholly behind the list" (0x4a02#16 :: behind) 0 2 none,
      loads "the largest offset" (0x48ff#16 :: behind) 0 0 none,
      check "a load needs code that starts at a multiple of four"
        ((step (0x4800#16 :: behind) false 0 (distinct f)).isNone),
      check "ldr r5, [pc, #1020] decodes" (decode 0x4dff#16 == some (.ldrPc 5#3 0xff#8)),
      check "a load of the lowest halfword first" (literal [0x4800#16, 0x4770#16, 0x0001#16, 0x8000#16] 0 0#8 ==
        some 0x80000001#32)]
    return Result.all (tests ++ branches)
end Tests.ArmStep
