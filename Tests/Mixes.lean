/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Fast
import Matchmark.Prove.Sat.Check
import Tests.Place

/-!
# Exclusive or of bits

Made-up code of exclusive ors, shifts and masks: numbers that are the same exclusive or of bits have to be in the same
row, and no others. Then come tables that are sums without carries, addresses that are known to be in a table, and
what is left of two sums when they are compared.
-/

set_option autoImplicit false

namespace Tests.Mixes

open Matchmark Matchmark.Prove Matchmark.Prove.Sat RV32 Place

/--
What a register holds, as the numbers that it has for some inputs: when all registers are zero at first, and when just
one bit of `a0` to `a3` is one. Numbers that are exclusive ors of bits are the same for every input if these are.
-/
private abbrev Form := Array Word

private def inputs : List (Array Word) :=
  let zero := Array.replicate 32 0#32
  zero :: (List.range 128).map fun i => zero.set! (10 + i / 32) (1#32 <<< (i % 32))

/-- Twelve instructions with four registers. An `and` with 1 can come right before a change of the sign. -/
private def madeUp (seed : Nat) : List Instr := Id.run do
  let masks : Array Word := #[1#32, 0xff#32, 0xfffffffe#32, 0xf0f0#32, 0x80000000#32, 0xffffffff#32]
  let mut g := mkStdGen seed
  let mut code := []
  for _ in [0:12] do
    let (n, g') := randNat g 0 0xffffffff
    g := g'
    let reg (k : Nat) : Reg := .ofNat 5 (10 + k % 4)
    let (to, one, other) := (reg n, reg (n / 4), reg (n / 16))
    let mask := masks.getD (n / 64 % 6) 0#32
    let amount : Word := .ofNat 32 ([1, 1, 4, 8, 24, 31].getD (n / 512 % 6) 0)
    code := code ++ match n / 4096 % 12 with
      | 0 | 1 | 2 => [.reg .xor to one other]
      | 3 => [.imm .xor to one mask]
      | 4 | 5 => [.imm .and to one mask]
      | 6 => [.imm .sll to one amount]
      | 7 | 8 => [.imm .srl to one amount]
      | 9 => [.imm .sra to one amount]
      | 10 => [.imm .and to one 1#32, .reg .sub to 0#5 to]
      | _ => [.imm .and to one 1#32, .imm .add to to 0xffffffff#32]
  return code

/-- What the registers hold after the code. The one that an instruction writes is worked out right after it. -/
private def ran (code : List Instr) (start : Array Word) : Array Word :=
  code.foldl (init := start) fun regs i =>
    let written := Fast.written i
    regs.set! written.toNat (read (exec (fun r => regs.getD r.toNat 0#32) i) written)

/-- What is in register `reg` after the code, for some registers. -/
private def formsOf (code : List Instr) (regs : List Nat) : List Form :=
  let after := (inputs.map (ran code)).toArray
  regs.map fun reg => after.map (·.getD reg 0#32)

/-- What is wrong with the rows and clauses for made-up code -/
private def wrong (seed : Nat) : Option String := Id.run do
  let code := madeUp seed
  let some s := code.foldlM step (Sat.start 32 []) | return some "gives up"
  let first := (Array.range 32).map fun i => if i = 0 then 0#32 else .ofNat 32 ((seed + i) * 2654435761)
  let regs := ran code first
  let all ← match numbers ((fresh 32).having s) first ((List.range 32).map s.row) with
    | .ok all => pure all
    | .error e => return some e
  let held := [10, 11, 12, 13].zip (formsOf code [10, 11, 12, 13])
  for (i, one) in held do
    if all.getD (s.row i) 0#32 != regs.getD i 0#32 then return some s!"register {i} has another number"
    for (j, other) in held do
      if (s.row i == s.row j) != (one == other) then return some s!"the rows of registers {j} and {i}"
  return none

/-- Eight rounds of CRC-32 on `a0`, and the same number from the words for the single bits -/
private def crc : Result :=
  let round : List Instr := [.imm .and 11#5 10#5 1#32, .reg .sub 11#5 0#5 11#5, .imm .and 11#5 11#5 0xedb88320#32,
    .imm .srl 10#5 10#5 1#32, .reg .xor 10#5 10#5 11#5]
  let rounds := (List.replicate 8 round).flatten
  let form := formsOf rounds [10]
  let word (bit : Nat) : Word := (form.headD #[]).getD (1 + bit) 0#32
  let bits := (List.range 8).flatMap fun bit => [.imm .sll 13#5 12#5 (.ofNat 32 (31 - bit)),
    .imm .sra 13#5 13#5 31#32, .imm .and 13#5 13#5 (word bit), .reg .xor 14#5 14#5 13#5]
  let start : List Instr := [.imm .add 12#5 10#5 0#32]
  let other := start ++ rounds ++ [.imm .srl 14#5 12#5 8#32] ++ bits
  check "eight rounds of CRC-32 are in another row than the words for eight bits" <|
    (other.foldlM step (Sat.start 32 [])).any fun s => s.row 10 == s.row 14 && s.row 10 != s.row 12

/-- A row behind the last one with a place has no mix. -/
private def places : Result :=
  check "row 511 has a place, and row 512 has none" <|
    ((Sat.start 32 []).mixOf 511 none).isSome && ((Sat.start 32 []).mixOf 512 none).isNone

/-! ## Tables -/

/-- The first `count` numbers of the table where bit `k` of the index changes the number by `changes[k]` -/
private def table (first : Nat) (changes : List Nat) (count : Nat) : List Nat :=
  (List.range count).map fun i => changes.zipIdx.foldl (fun n (d, k) => if i.testBit k then n ^^^ d else n) first

/-- Whether `basis` gives each number of the list -/
private def fitsAll (depth : Nat) (numbers : List Nat) (found : Nat × List (Nat × Nat)) : Bool :=
  numbers.zipIdx.all fun (n, i) => placeAt i.testBit depth == i && valueAt i.testBit found.1 found.2 == n

private def tables : List Result := (List.range 9).flatMap fun depth =>
  let changes := (List.range depth).map fun k => (k + depth + 3) * 2654435761 % 2 ^ 32
  [2 ^ depth, 2 ^ depth - 2 ^ depth / 4, 2 ^ depth / 2 + 1].flatMap fun count =>
    let numbers := table 77 changes count
    check s!"a table of {count} numbers and depth {depth} is not taken apart"
        ((basis depth numbers).any (fitsAll depth numbers)) ::
      -- with one other number, it is only of this kind if this number is all that its bit decides about
      [0, 1, count / 2, count - 1].map fun i =>
        let other := numbers.set i ((numbers.getD i 0) ^^^ 4)
        let found := basis depth other
        check s!"a table of {count} numbers and depth {depth} with another number {i}: {found.isSome}" <|
          found.all (fitsAll depth other) && (found.isNone || count < 2 ^ depth || depth < 2)

/-! ## Addresses -/

/--
How far the address is behind the start of a table is `(a0 & mask) << shift`. The largest number that this can be is
the one with all bits of the mask. It has to be in the table, and a multiple of the size `n`.
-/
private def inside : List Result :=
  [1, 3, 5, 6, 15, 16, 255].flatMap fun mask => [0, 1, 2].flatMap fun shift => [1, 2, 4].map fun n =>
    let state := [Instr.imm .and 10#5 10#5 (.ofNat 32 mask), .imm .sll 10#5 10#5 (.ofNat 32 shift)].foldlM step
      (Sat.start 32 [])
    let last := mask <<< shift
    let counts := [1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 31, 32, 63, 64, 255, 256]
    check s!"(a0 & {mask}) << {shift} in a table with numbers of {n} bytes" <| state.any fun s => counts.all fun count =>
      let found := s.inside (s.row 10) count n
      let right := last < count * n && last % n == 0
      -- if the count is no power of two, the mix does not show it for each mask
      if count.isPowerOfTwo then found == right else !found || right

/-- Nothing is known of an address that depends on a number without a mask, or on a sum. -/
private def anywhere : Result :=
  let state := [Instr.imm .and 11#5 11#5 3#32, .reg .add 12#5 11#5 13#5].foldlM step (Sat.start 32 [])
  check "an address that can be anywhere is in a table" <| state.any fun s =>
    !s.inside (s.row 10) 256 1 && !s.inside (s.row 12) 256 1 && s.inside (s.row 11) 4 1 && !s.inside (s.row 11) 3 1

/-! ## Two sums -/

/-- Code, and the row that is compared with a number instead of `a2` and `a3`, if there is one -/
private def sums : List (String × List Instr × Option (Nat × Word)) := [
  ("`a0 + a1` and `a0 + 3`", [.reg .add 12#5 10#5 11#5, .imm .add 13#5 10#5 3#32], some (11, 3#32)),
  ("`a0 + 3` and `a0 + a1`", [.imm .add 12#5 10#5 3#32, .reg .add 13#5 10#5 11#5], some (11, 3#32)),
  ("`a0 + a1 + 8` and `a0 + 1`", [.reg .add 12#5 10#5 11#5, .imm .add 12#5 12#5 8#32, .imm .add 13#5 10#5 1#32],
    some (11, 0xfffffff9#32)),
  ("`a0 + a1` and `a0`", [.reg .add 12#5 10#5 11#5, .imm .add 13#5 10#5 0#32], some (11, 0#32)),
  ("`a1` and 5", [.imm .add 12#5 11#5 0#32, .imm .add 13#5 0#5 5#32], some (11, 5#32)),
  ("`a0 + a1` and `a0 + a4`", [.reg .add 12#5 10#5 11#5, .reg .add 13#5 10#5 14#5], none),
  -- twice the same number can be the same for two numbers
  ("`a0 + a1 + a1` and `a0`", [.reg .add 12#5 10#5 11#5, .reg .add 12#5 12#5 11#5, .imm .add 13#5 10#5 0#32], none)]

private def compared : List Result := sums.map fun (label, code, right) =>
  check s!"what is compared for {label}" <| (code.foldlM step (Sat.start 32 [])).any fun s =>
    let before := (fresh 32).having s
    let (x, y, after) := before.sides s.row (s.row 12) (s.row 13)
    match right with
    | none => (x, y, after.next) == (s.row 12, s.row 13, before.next)
    | some (row, value) => x == row && (Total.ofRow after.sums y).bind Total.number == some value

def suite : Suite where
  name := "exclusive or of bits"
  run _ := return .all <| crc :: places :: anywhere :: tables ++ inside ++ compared ++
    (List.range 1000).map fun seed =>
      let found := wrong seed
      check s!"made-up code {seed}: {found.getD ""}" found.isNone

end Tests.Mixes
