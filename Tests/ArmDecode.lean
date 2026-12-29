/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Armv6M
import Tests.Suite

/-! Compare every halfword and every operand with the recorded objdump output. -/
set_option autoImplicit false

namespace Tests.ArmDecode
open Matchmark.Armv6M

def recorded : List Nat → Option (Nat × Instr)
  | [w, 1, d, n, m] => some (w, .adds (.ofNat 3 d) (.ofNat 3 n) (.ofNat 3 m))
  | [w, 2, d, n, m] => some (w, .subs (.ofNat 3 d) (.ofNat 3 n) (.ofNat 3 m))
  | [w, 3, d, i] => some (w, .movs (.ofNat 3 d) (.ofNat 8 i))
  | [w, 4, d, m] => some (w, .ands (.ofNat 3 d) (.ofNat 3 m))
  | [w, 5, d, m] => some (w, .lsrs (.ofNat 3 d) (.ofNat 3 m))
  | [w, 6] => some (w, .bxLr)
  | [w, 7, d, m] => some (w, .eors (.ofNat 3 d) (.ofNat 3 m))
  | [w, 8, d, m] => some (w, .orrs (.ofNat 3 d) (.ofNat 3 m))
  | [w, 9, d, m] => some (w, .bics (.ofNat 3 d) (.ofNat 3 m))
  | [w, 10, d, m] => some (w, .mvns (.ofNat 3 d) (.ofNat 3 m))
  | [w, 11, d, n, i] => some (w, .addsConst (.ofNat 3 d) (.ofNat 3 n) (.ofNat 8 i))
  | [w, 12, d, n, i] => some (w, .subsConst (.ofNat 3 d) (.ofNat 3 n) (.ofNat 8 i))
  | [w, 13, d, i] => some (w, .addsConst (.ofNat 3 d) (.ofNat 3 d) (.ofNat 8 i))
  | [w, 14, d, i] => some (w, .subsConst (.ofNat 3 d) (.ofNat 3 d) (.ofNat 8 i))
  | [w, 15, d, n] => some (w, .rsbs (.ofNat 3 d) (.ofNat 3 n))
  | [w, 16, d, m, i] => some (w, .lslsConst (.ofNat 3 d) (.ofNat 3 m) (.ofNat 5 i))
  | [w, 17, d, m, i] => some (w, .lsrsConst (.ofNat 3 d) (.ofNat 3 m) (.ofNat 5 i))
  | [w, 18, d, m, i] => some (w, .asrsConst (.ofNat 3 d) (.ofNat 3 m) (.ofNat 5 i))
  | [w, 19, n, i] => some (w, .cmpConst (.ofNat 3 n) (.ofNat 8 i))
  | [w, 20, n, m] => some (w, .cmp (.ofNat 15 n) (.ofNat 15 m))
  | [w, 21, n, m] => some (w, .cmn (.ofNat 3 n) (.ofNat 3 m))
  | [w, 22, n, m] => some (w, .tst (.ofNat 3 n) (.ofNat 3 m))
  | [w, 23, d, m] => some (w, .lsls (.ofNat 3 d) (.ofNat 3 m))
  | [w, 24, d, m] => some (w, .asrs (.ofNat 3 d) (.ofNat 3 m))
  | [w, 25, d, m] => some (w, .rors (.ofNat 3 d) (.ofNat 3 m))
  | [w, 26, d, m] => some (w, .adcs (.ofNat 3 d) (.ofNat 3 m))
  | [w, 27, d, m] => some (w, .sbcs (.ofNat 3 d) (.ofNat 3 m))
  | [w, 28, d, m] => some (w, .bytes .sxtb (.ofNat 3 d) (.ofNat 3 m))
  | [w, 29, d, m] => some (w, .bytes .sxth (.ofNat 3 d) (.ofNat 3 m))
  | [w, 30, d, m] => some (w, .bytes .uxtb (.ofNat 3 d) (.ofNat 3 m))
  | [w, 31, d, m] => some (w, .bytes .uxth (.ofNat 3 d) (.ofNat 3 m))
  | [w, 32, d, m] => some (w, .bytes .rev (.ofNat 3 d) (.ofNat 3 m))
  | [w, 33, d, m] => some (w, .bytes .rev16 (.ofNat 3 d) (.ofNat 3 m))
  | [w, 34, d, m] => some (w, .bytes .revsh (.ofNat 3 d) (.ofNat 3 m))
  | [w, 35, d, m] => some (w, .mov (.ofNat 15 d) (.ofNat 15 m))
  | [w, 36, d, m] => some (w, .add (.ofNat 15 d) (.ofNat 15 m))
  | [w, 37] => some (w, .nop)
  | [w, 38, t, i] => if i % 4 == 0 then some (w, .ldrPc (.ofNat 3 t) (.ofNat 8 (i / 4))) else none
  | _ => none

/-- Objdump accepts reserved BX encodings and CMP T2 with two low registers. -/
def reserved (w : Nat) : Bool :=
  (0x4500 ≤ w && w ≤ 0x453f) || w = 0x4771 || w = 0x4772 || w = 0x4773 ||
  w = 0x4775 || w = 0x4776 || w = 0x4777

def suite : Suite where
  name := "Arm decode against objdump"
  run _ := do
    let lines ← IO.FS.lines "Tests/data/arm-decode.txt"
    let mut expected : Array (Option Instr) := Array.replicate 65536 none
    let mut failures : List String := []
    if lines.size != 20523 then
      failures := [s!"record has {lines.size} lines, expected 20523"]
    for line in lines do
      match (line.splitOn " ").mapM String.toNat? >>= recorded with
      | none => failures := s!"unreadable line {line}" :: failures
      | some (w, instr) =>
        if w >= 65536 then
          failures := s!"out-of-range halfword {w}" :: failures
        else if reserved w then
          if w ≥ 0x4500 && w ≤ 0x453f then
            if !(match instr with | .cmp .. => true | _ => false) then
              failures := s!"unexpected reserved comparison {w}" :: failures
          else if instr != .bxLr then failures := s!"unexpected nonzero low bits {w}" :: failures
        else if expected[w]! != none then
          failures := s!"duplicate halfword {w}" :: failures
        else
          expected := expected.set! w (some instr)
    let mut count := 0
    for w in [:65536] do
      let actual := decode (.ofNat 16 w)
      if actual != expected[w]! then
        count := count + 1
        if count ≤ 20 then
          failures := s!"{w}: objdump record {repr expected[w]!}, model {repr actual}" :: failures
    if count > 20 then failures := s!"and {count - 20} more disagreements" :: failures
    return { count := 65536, failures := failures.reverse }

end Tests.ArmDecode
