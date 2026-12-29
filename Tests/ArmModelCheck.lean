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

/--
Run the instruction at `index` of `code` once and compare with the rest of a line: the flags, r0 to r14 before,
then the flags and r0 to r14 after.
-/
def compare (line : List Nat) (code : List (BitVec 16)) (aligned : Bool) (index : Nat) (rest : List Nat) :
    Option String := do
  let (f :: rest) := rest | some s!"unreadable line {line}"
  if rest.length != 31 then return s!"unreadable line {line}"
  let before := rest.take 15
  let outFlags := rest[15]!
  let after := rest.drop 16
  let w := code[index]?.getD 0
  let some _instr := decode w | some s!"{w}: instruction not covered"
  let s : State := ⟨fun r => .ofNat 32 (before[r.val]?.getD 0), flags f⟩
  match step code aligned index s with
  | some (.at next result) =>
    if next != index + 1 then some s!"{w}: goes to {next}" else
    if result.flags != flags outFlags then
      some s!"{w}: flags {repr result.flags}, QEMU {repr (flags outFlags)}"
    else
      let wrong ← (List.range 15).find? fun n =>
        result.regs (Fin.ofNat 15 n) != .ofNat 32 (after[n]?.getD 0)
      some s!"{w}: r{wrong} differs from QEMU"
  | _ => some s!"{w}: unexpected step"

/-- A line holds the instruction, the flags, r0 to r14 before, then the flags and r0 to r14 after. -/
def checkExecute : List Nat → Option String
  | line@(w :: rest) => compare line [.ofNat 16 w] false 0 rest
  | line => some s!"unreadable line {line}"

/--
A line holds the index of the load, the number of halfwords of code that starts at a multiple of four, the
halfwords, and then what `compare` reads.
-/
def checkLoad : List Nat → Option String
  | line@(index :: n :: rest) => compare line ((rest.take n).map (.ofNat 16)) true index (rest.drop n)
  | line => some s!"unreadable line {line}"

def checkReturn : List Nat → Option String
  | [lr, status, target] =>
    let s : State := ⟨fun r => if r.val == 14 then .ofNat 32 lr else 0, flags 0⟩
    match step [0x4770#16] false 0 s with
    | some (.exit e) => if status == 1 && e.target == .ofNat 32 target then none
                        else some s!"return {lr}: target disagrees with QEMU"
    | none => if status == 2 then none else some s!"return {lr}: fault disagrees with QEMU"
    | _ => some s!"return {lr}: unexpected step"
  | line => some s!"unreadable return line {line}"

/-- Some mistakes show only with the smallest and the largest numbers. -/
def extremes : List Nat := [0, 1, 0xffffffff, 0x80000000, 0x7fffffff]

/-- Every pair of `extremes` has a recorded `bics` of two different registers. -/
def extremeRuns : IO Result := do
  let lines ← IO.FS.lines "Tests/data/arm-execute.txt"
  let pairs := lines.toList.filterMap fun line => do
    let w :: _ :: before ← (line.splitOn " ").mapM String.toNat? | none
    let .bics d m ← decode (.ofNat 16 w) | none
    if d = m then none else some ((← before[d.toNat]?), (← before[m.toNat]?))
  let missing := (extremes.flatMap fun x => extremes.map fun y => (x, y)).filter (!pairs.contains ·)
  return check s!"no run of bics with {missing}" missing.isEmpty

def suite : Suite where
  name := "Arm execution against QEMU"
  run _ := return .all [← extremeRuns, ← Tests.ModelCheck.file "Tests/data/arm-execute.txt" 8988 checkExecute,
    ← Tests.ModelCheck.file "Tests/data/arm-return.txt" 2 checkReturn,
    ← Tests.ModelCheck.file "Tests/data/arm-load.txt" 256 checkLoad,
    check "return keeps address bit 1" ((checkReturn [3, 1, 2]).isNone)]
end Tests.ArmModelCheck
