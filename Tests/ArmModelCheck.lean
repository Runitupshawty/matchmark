/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Armv6M
import Tests.ModelCheck

set_option autoImplicit false
namespace Tests.ArmModelCheck
open Matchmark.Armv6M

def flags (n : Nat) : Flags := ⟨n / 8 % 2 == 1, n / 4 % 2 == 1, n / 2 % 2 == 1, n % 2 == 1⟩

def checkExecute : List Nat → Option String
  | [w, f, a, b, c, d, e, g, h, i, outFlags, oa, ob, oc, od, oe, og, oh, oi, o8, o9, o10, o11, o12, osp, olr] => do
    let some _instr := decode (.ofNat 16 w) | some s!"{w}: instruction not covered"
    let before := #[a, b, c, d, e, g, h, i, 0x12340008, 0x12340009,
      0x1234000a, 0x1234000b, 0x1234000c, 0x20004000, 0x12345679]
    let after := #[oa, ob, oc, od, oe, og, oh, oi, o8, o9, o10, o11, o12, osp, olr]
    let s : State := ⟨fun r => .ofNat 32 (before[r.val]?.getD 0), flags f⟩
    match step [.ofNat 16 w] 0 s with
    | some (.at 1 result) =>
      if result.flags != flags outFlags then
        some s!"{w}: flags {repr result.flags}, QEMU {repr (flags outFlags)}"
      else
        let wrong ← (List.range 15).find? fun n =>
          result.regs (Fin.ofNat 15 n) != .ofNat 32 (after[n]?.getD 0)
        some s!"{w}: r{wrong} differs from QEMU"
    | _ => some s!"{w}: unexpected step"
  | line => some s!"unreadable line {line}"

def checkReturn : List Nat → Option String
  | [lr, status, target] =>
    let s : State := ⟨fun r => if r.val == 14 then .ofNat 32 lr else 0, flags 0⟩
    match step [0x4770#16] 0 s with
    | some (.exit e) => if status == 1 && e.target == .ofNat 32 target then none
                        else some s!"return {lr}: target disagrees with QEMU"
    | none => if status == 2 then none else some s!"return {lr}: fault disagrees with QEMU"
    | _ => some s!"return {lr}: unexpected step"
  | line => some s!"unreadable return line {line}"

def suite : Suite where
  name := "Arm execution against QEMU"
  run _ := return .all [← Tests.ModelCheck.file "Tests/data/arm-execute.txt" 5200 checkExecute,
    ← Tests.ModelCheck.file "Tests/data/arm-return.txt" 2 checkReturn,
    check "return keeps address bit 1" ((checkReturn [3, 1, 2]).isNone)]
end Tests.ArmModelCheck
