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
  match step [code] 0 s with
  | some (.at 1 t) => check label (t.regs ⟨0, by decide⟩ == expected && t.flags == ef &&
      t.regs ⟨2, by decide⟩ == 0x12345678#32 && t.regs ⟨1, by decide⟩ == b)
  | _ => check label false

-- Neither a missing instruction nor a calculation without a return can finish a run.
example (e : Exit) (s : State) : ¬ Returns [] e 0 s := by
  intro h
  cases h with
  | ret h => simp [step] at h
  | step h _ => simp [step] at h

example (e : Exit) (s : State) : ¬ Returns [0x2000#16] e 0 s := by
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
      check "odd lr returns with cleared bit and unchanged state" (match step [0x4770#16] 0 (initial 2#32 3#32 0x101#32 f) with
        | some (.exit e) => e.target == 0x100#32 && e.state.flags == f && e.state.regs ⟨0, by decide⟩ == 2#32
        | _ => false),
      check "even lr does not return" (match step [0x4770#16] 0 (initial 2#32 3#32 0x100#32 f) with | none => true | _ => false),
      check "unknown instruction is not covered" (match step [0xde00#16] 0 (initial 0#32 0#32 1#32 f) with | none => true | _ => false),
      check "past end is not covered" (match step [] 0 (initial 0#32 0#32 1#32 f) with | none => true | _ => false)]
    return Result.all tests
end Tests.ArmStep
