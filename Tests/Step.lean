/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Paths
import Tests.Place

/-!
One instruction on unknown inputs: in which row its result is, and whether that takes clauses.

If both numbers are the same in every run, the result has to be calculated right away. If the result is just
one of the two numbers, as in `a + 0`, it has to be in the row of that number.
-/

set_option autoImplicit false

namespace Tests.Step

open Matchmark Matchmark.Prove.Sat RV32 Place

private def ops : List Op := [.add, .sub, .sll, .slt, .sltu, .xor, .srl, .sra, .or, .and]

/-- Numbers at which something changes, and two others. -/
private def special : List Word :=
  [0#32, 1#32, 31#32, 0x7fffffff#32, 0x80000000#32, 0xffffffff#32, 0x12345678#32, 0xdeadbeef#32]

/--
What is wrong when the instruction is done with `a` in row 1 and `b` in row 2. Row 0 and those in `known`
hold a number that is the same in every run. `same` is the row in which the result has to be, if it is one of
the two numbers, and `number` says whether the result is the same in every run.
-/
private def wrong (i : Instr) (a b result : Word) (known : List Nat) (same : Option Nat) (number : Bool) :
    Option String :=
  let start := #[0#32, a, b]
  let before : State :=
    { row := id, next := 3, families := [], known := [], results := []
      constants := (0 :: known).map fun q => ⟨start.getD q 0#32, q⟩ }
  match step before i with
  | none => some "gives up"
  | some after =>
    let s := (fresh 3).having after
    let all := numbers s start
    let count := (newRows (fun r => start.getD r.toNat 0#32) i).length
    let isNew := !before.constants.any (·.value == result)
    if !satisfied s all then some "a clause is false"
    else if all.getD (after.row 3) 0#32 != result then some "another result"
    else if after.row 1 != 1 || after.row 2 != 2 then some "another register has moved"
    else if after.next != 3 + count then some "another number of rows"
    else if after.families.isEmpty != (number || same.isSome) then some "clauses are missing or not needed"
    else if number then
      if !after.constants.any fun c => c.row == after.row 3 && c.value == result then some "the number is not known"
      else if after.constants.length != before.constants.length + isNew.toNat then some "a number has two rows"
      else none
    else if same.any (· != after.row 3) then some "the result has another row"
    else
      -- the second time there is nothing new
      match step after i with
      | none => some "gives up the second time"
      | some again =>
        if again.row 3 == after.row 3 && again.families.length == after.families.length &&
          again.known.length == after.known.length then none else some "calculated again"

private def one (op : Op) (a b : Word) : List Result :=
  let result := op.eval a b
  -- the operation gives back its first number, whatever it is, or its second one
  let first := special.all fun x => op.eval x b == x
  let second := special.all fun y => op.eval a y == y
  let test (what : String) (i : Instr) (known : List Nat) (ka kb : Bool) :=
    let same := if kb && first then some 1 else if ka && second then some 2 else none
    let found := wrong i a b result known same (ka && kb)
    check s!"{repr op} of {a.toNat} and {b.toNat}, {what}: {found.getD ""}" found.isNone
  [test "none known" (.reg op 3#5 1#5 2#5) [] false false,
    test "the first known" (.reg op 3#5 1#5 2#5) [1] true false,
    test "the second known" (.reg op 3#5 1#5 2#5) [2] false true,
    test "both known" (.reg op 3#5 1#5 2#5) [1, 2] true true,
    test "the second in the instruction" (.imm op 3#5 1#5 b) [] false true,
    test "the first known, the second in the instruction" (.imm op 3#5 1#5 b) [1] true true]

def suite : Suite where
  name := "Step clauses"
  run := return Result.all <|
    (ops.flatMap fun op => special.flatMap fun a => special.flatMap fun b => one op a b) ++
    special.map fun a =>
      let found := wrong (.lui 3#5 a) 5#32 6#32 a [] none true
      check s!"lui {a.toNat}: {found.getD ""}" found.isNone

end Tests.Step
