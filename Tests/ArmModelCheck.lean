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

/-- A line holds the instruction, the flags, r0 to r14 before, then the flags and r0 to r14 after. -/
def checkExecute (line : List Nat) : Option String := do
  let (w :: f :: rest) := line | some s!"unreadable line {line}"
  if rest.length != 31 then return s!"unreadable line {line}"
  let before := rest.take 15
  let outFlags := rest[15]!
  let after := rest.drop 16
  let some _instr := decode (.ofNat 16 w) | some s!"{w}: instruction not covered"
  let s : State := ⟨fun r => .ofNat 32 (before[r.val]?.getD 0), flags f⟩
  match step [.ofNat 16 w] false 0 s with
  | some (.at 1 result) =>
    if result.flags != flags outFlags then
      some s!"{w}: flags {repr result.flags}, QEMU {repr (flags outFlags)}"
    else
      let wrong ← (List.range 15).find? fun n =>
        result.regs (Fin.ofNat 15 n) != .ofNat 32 (after[n]?.getD 0)
      some s!"{w}: r{wrong} differs from QEMU"
  | _ => some s!"{w}: unexpected step"

def checkReturn : List Nat → Option String
  | [lr, status, target] =>
    let s : State := ⟨fun r => if r.val == 14 then .ofNat 32 lr else 0, flags 0⟩
    match step [0x4770#16] false 0 s with
    | some (.exit e) => if status == 1 && e.target == .ofNat 32 target then none
                        else some s!"return {lr}: target disagrees with QEMU"
    | none => if status == 2 then none else some s!"return {lr}: fault disagrees with QEMU"
    | _ => some s!"return {lr}: unexpected step"
  | line => some s!"unreadable return line {line}"

def suite : Suite where
  name := "Arm execution against QEMU"
  run _ := return .all [← Tests.ModelCheck.file "Tests/data/arm-execute.txt" 7763 checkExecute,
    ← Tests.ModelCheck.file "Tests/data/arm-return.txt" 2 checkReturn,
    check "return keeps address bit 1" ((checkReturn [3, 1, 2]).isNone)]
end Tests.ArmModelCheck
