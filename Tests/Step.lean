/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Check
import Tests.Place

/-!
One instruction on unknown inputs: in which row its result is, and whether that takes clauses.

If both numbers are the same in every run, the result has to be calculated right away. If the result is just
one of the two numbers, as in `a + 0`, it has to be in the row of that number.

Several instructions that add and subtract: the same start with the same constant has to be the same row, and
nothing else.
-/

set_option autoImplicit false

namespace Tests.Step

open Matchmark Matchmark.Prove Matchmark.Prove.Sat RV32 Place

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
  let empty : Matchmark.Prove.Sat.State :=
    { row := .of (List.range 32), next := 3, families := [], known := [], results := .empty, constants := .empty
      sums := .empty }
  let before := (0 :: known).foldl (fun s q => s.knowing q (start.getD q 0#32)) empty
  match step before i with
  | none => some "gives up"
  | some after =>
    let s := (fresh 3).having after
    let all := numbers s start
    let count := (newRows (fun r => start.getD r.toNat 0#32) i).length
    let isNew := (before.holding result).isNone
    if !satisfied s all then some "a clause is false"
    else if !(loose s all (a.toNat + b.toNat)).isEmpty then some "a row can hold another number"
    else if all.getD (after.row 3) 0#32 != result then some "another result"
    else if after.row 1 != 1 || after.row 2 != 2 then some "another register has moved"
    else if after.next != 3 + count then some "another number of rows"
    else if after.families.isEmpty != (number || same.isSome) then some "clauses are missing or not needed"
    else if number then
      if after.number (after.row 3) != some result then some "the number is not known"
      -- every number is there by its row and by its value
      else if after.constants.all.length != before.constants.all.length + 2 * isNew.toNat then some "a number has two rows"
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

/-- Whoever looks for something should not have to go through many other things. -/
private def shortLists : Result :=
  let filled := (List.range 1024).foldl (fun t n => t.add n n) Index.empty
  check "1024 things are not in short lists" <| (List.range 1024).all fun n =>
    (filled.get n).length == 4 && (filled.get n).contains n

/-- Does these instructions. At the start, register `i` is in row `i`. -/
private def after (code : List Instr) : Option Matchmark.Prove.Sat.State := code.foldlM step (Sat.start 32 [])

private def sums : List Result := [
    -- `addi sp, sp, -32; addi sp, sp, 32`
    check "`sp` down and up again is in another row" <|
      (after [.imm .add 2#5 2#5 (-32#32), .imm .add 2#5 2#5 32#32]).any (·.row 2 == 2),
    -- `li t0, 32; add sp, sp, t0; sub sp, sp, t0`
    check "`sp` up and down again by a register is in another row" <|
      (after [.imm .add 5#5 0#5 32#32, .reg .add 2#5 2#5 5#5, .reg .sub 2#5 2#5 5#5]).any (·.row 2 == 2),
    -- `addi a1, a0, 40; addi a2, a0, 8; sub a3, a1, a2`
    check "the difference of two pointers is not known" <|
      (after [.imm .add 11#5 10#5 40#32, .imm .add 12#5 10#5 8#32, .reg .sub 13#5 11#5 12#5]).any fun s =>
        s.number (s.row 13) == some 32#32]

/-- A number that starts from another one and has something more. What starts from number 0 is known. -/
private structure Sum where
  start : Nat
  plus : Word
deriving BEq, Inhabited

/-- `x + y` or `x - y`, if it has just one start. -/
private def combined (op : Op) (x y : Sum) : Option Sum :=
  match op with
  | .add =>
    if y.start == 0 then some ⟨x.start, x.plus + y.plus⟩
    else if x.start == 0 then some ⟨y.start, x.plus + y.plus⟩ else none
  | _ =>
    if y.start == 0 then some ⟨x.start, x.plus - y.plus⟩
    else if x.start == y.start then some ⟨0, x.plus - y.plus⟩ else none

/-- Twelve instructions that add and subtract. They have four registers, so the same sum often turns up again. -/
private def madeUp (seed : Nat) : List Instr := Id.run do
  let constants : Array Word :=
    #[0#32, 1#32, 4#32, 8#32, 0xfffffffc#32, 0xfffffff8#32, 0x80000000#32, 0xffffffff#32]
  let mut g := mkStdGen seed
  let mut code := []
  for _ in [0:12] do
    let (n, g') := randNat g 0 0xffffffff
    g := g'
    let reg (k : Nat) : Reg := .ofNat 5 (10 + k % 4)
    let op := if (n / 4).testBit 0 then Op.add else .sub
    let c := constants.getD (n / 8 % 8) 0#32
    let i := match n / 64 % 8 with
      | 0 => .lui (reg n) c
      | 1 | 2 | 3 => .reg op (reg n) (reg (n / 512)) (reg (n / 2048))
      | _ => .imm op (reg n) (reg (n / 512)) c
    code := i :: code
  return code

/--
What is wrong with the rows and clauses for made-up code. What each register holds is written down as a `Sum`,
so it is known which registers have to be in the same row, and which instructions need clauses.
-/
private def wrongSums (seed : Nat) : Option String := Id.run do
  let first := (List.range 32).map fun i => if i = 0 then 0#32 else .ofNat 32 ((seed + i) * 2654435761)
  let mut s := Sat.start 32 []
  let mut regs : Regs := fun i => first.getD i.toNat 0#32
  let mut held : Array Sum := (Array.range 32).map (⟨·, 0#32⟩)
  -- every number so far, and the calculations that gave a new start
  let mut seen := held.toList
  let mut starts : Array (Op × Sum × Sum) := #[]
  for i in madeUp seed do
    let some t := step s i | return some "gives up"
    let known (c : Word) : Sum := ⟨0, c⟩
    let (op, rd, x, y) := match i with
      | .reg op rd a b => (op, rd, held[a.toNat]!, held[b.toNat]!)
      | .imm op rd a c => (op, rd, held[a.toNat]!, known c)
      | .lui rd c => (.add, rd, known c, known 0#32)
      | _ => (.add, 0#5, known 0#32, known 0#32)
    let start := (starts.findIdx? fun (op', a, b) =>
      op' == op && (a == x && b == y || op == .add && a == y && b == x)).getD starts.size
    let result := (combined op x y).getD ⟨32 + start, 0#32⟩
    if result.start == 32 + starts.size then starts := starts.push (op, x, y)
    if (t.families.length != s.families.length) != (result.start != 0 && !seen.contains result) then
      return some s!"{repr i}: clauses are missing or not needed"
    s := t
    regs := exec regs i
    held := held.set! rd.toNat result
    seen := result :: seen
  let all := numbers ((fresh 32).having s) first.toArray
  if !satisfied ((fresh 32).having s) all then return some "a clause is false"
  if !(loose ((fresh 32).having s) all seed).isEmpty then return some "a row can hold another number"
  for i in [0:32] do
    if all.getD (s.row i) 0#32 != read regs (.ofNat 5 i) then return some s!"register {i} has another number"
    for j in [0:i] do
      if (s.row i == s.row j) != (held[i]! == held[j]!) then return some s!"the rows of registers {j} and {i}"
  return none

def suite : Suite where
  name := "Step clauses"
  run := return Result.all <| [
    .all <| ([.xor, .sub, .slt, .sltu, .rem, .remu] : List Op).map fun op =>
      check s!"{repr op} same row is zero" (match short op 1 1 none none with | some (.number v) => v == 0#32 | _ => false),
    .all <| ([.and, .or] : List Op).map fun op =>
      check s!"{repr op} same row stays" (match short op 1 1 none none with | some (.row n) => n == 1 | _ => false),
    check "remainder of zero by itself is zero" (Op.eval .rem 0#32 0#32 == 0#32 && Op.eval .remu 0#32 0#32 == 0#32),
    check "different rows are not simplified" ((short .xor 1 2 none none).isNone)] ++ shortLists :: sums ++
    ((List.range 1000).map fun seed =>
      let found := wrongSums seed
      check s!"sums {seed}: {found.getD ""}" found.isNone) ++
    (ops.flatMap fun op => special.flatMap fun a => special.flatMap fun b => one op a b) ++
    special.map fun a =>
      let found := wrong (.lui 3#5 a) 5#32 6#32 a [] none true
      check s!"lui {a.toNat}: {found.getD ""}" found.isNone

end Tests.Step
