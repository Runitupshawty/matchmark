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

/-- The number in this register, if it is the same in every run. -/
private def known (s : Matchmark.Prove.Sat.State) (reg : Nat) : Option Word :=
  (Total.ofRow s.sums (s.row reg)).bind Total.number

/--
What is wrong when the instruction is done with `a` in row 1 and `b` in row 2. Row 0 and those in `sure`
hold a number that is the same in every run. `same` is the row in which the result has to be, if it is one of
the two numbers, and `number` says whether the result is the same in every run.
-/
private def wrong (i : Instr) (a b result : Word) (sure : List Nat) (same : Option Nat) (number : Bool) :
    Option String :=
  let start := #[0#32, a, b]
  let empty : Matchmark.Prove.Sat.State :=
    { row := .of (List.range 32), next := 3, families := [], known := [], results := .empty, sums := .empty }
  let before := (0 :: sure).foldl (fun s q => s.knowing q (start.getD q 0#32)) empty
  match step before i with
  | none => some "gives up"
  | some after =>
    let count := (newRows (fun r => start.getD r.toNat 0#32) i).length
    let isNew := (before.holding result).isNone
    match numbers ((fresh 3).having after) start [after.row 3] with
    | .error e => some e
    | .ok all =>
    if all.getD (after.row 3) 0#32 != result then some "another result"
    else if after.row 1 != 1 || after.row 2 != 2 then some "another register has moved"
    else if after.next != 3 + count then some "another number of rows"
    else if after.families.isEmpty != (number || same.isSome) then some "clauses are missing or not needed"
    else if number then
      if known after 3 != some result then some "the number is not known"
      -- every number is there by its row and by its total
      else if after.sums.all.length != before.sums.all.length + 2 * isNew.toNat then some "a number has two rows"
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
  let test (what : String) (i : Instr) (sure : List Nat) (ka kb : Bool) :=
    let same := if kb && first then some 1 else if ka && second then some 2 else none
    -- no bit of a number is left under a mask of 0
    let nothing := op == .and && (ka && a == 0#32 || kb && b == 0#32)
    let found := wrong i a b result sure same (ka && kb || nothing)
    check s!"{repr op} of {a.toNat} and {b.toNat}, {what}: {found.getD ""}" found.isNone
  [test "none known" (.reg op 3#5 1#5 2#5) [] false false,
    test "the first known" (.reg op 3#5 1#5 2#5) [1] true false,
    test "the second known" (.reg op 3#5 1#5 2#5) [2] false true,
    test "both known" (.reg op 3#5 1#5 2#5) [1, 2] true true,
    test "the second in the instruction" (.imm op 3#5 1#5 b) [] false true,
    test "the first known, the second in the instruction" (.imm op 3#5 1#5 b) [1] true true]

/-- Shifts by a number in the instruction, also by numbers that are too large. -/
private def shifts : List Result :=
  check "a shift by a number in the instruction takes a row for the number and one for the result"
      (([.sll, .srl, .sra] : List Op).all fun op =>
        (step { Sat.start 32 [] with next := 32 } (.imm op 11#5 10#5 7#32)).any (·.next == 34)) ::
    (([.sll, .srl, .sra] : List Op).flatMap fun op => (List.range 70).flatMap fun n =>
      [0x80000001#32, 0x7ffffffe#32, 0xdeadbeef#32].map fun a =>
        let amount := BitVec.ofNat 32 n
        let same := if n % 32 = 0 then some 1 else none
        let found := wrong (.imm op 3#5 1#5 amount) a 6#32 (op.eval a amount) [] same false
        check s!"{repr op} of {a.toNat} by {n}: {found.getD ""}" found.isNone)

/-- After a shift or a mask by a known number it is known which bits are zero. -/
private def zeroBits : List Result :=
  let zeros (i : Instr) (sure : Option (Nat × Word)) : Option Word := do
    let before := { Sat.start 32 [] with next := 32 }
    let after ← step (sure.elim before fun (q, value) => before.knowing q value) i
    some (((after.known.filter (·.row == after.row 3)).map (·.zeros)).foldl (· ||| ·) 0#32)
  [check "the lowest bits after a shift to the left" (zeros (.imm .sll 3#5 1#5 12#32) none == some 0xfff#32),
    check "the highest bits after a shift to the right" (zeros (.imm .srl 3#5 1#5 12#32) none == some 0xfff00000#32),
    check "no bits after a shift that repeats the highest bit" (zeros (.imm .sra 3#5 1#5 12#32) none == some 0#32),
    check "the bits outside a mask in the instruction"
      (zeros (.imm .and 3#5 1#5 0xff#32) none == some 0xffffff00#32),
    check "the bits outside a mask in the first register"
      (zeros (.reg .and 3#5 1#5 2#5) (some (1, 0xff00#32)) == some 0xffff00ff#32),
    check "the bits outside a mask in the second register"
      (zeros (.reg .and 3#5 1#5 2#5) (some (2, 0xff00#32)) == some 0xffff00ff#32),
    check "no bits after a mask that is not known" (zeros (.reg .and 3#5 1#5 2#5) none == some 0#32)]

/-- Whoever looks for something should not have to go through many other things. -/
private def shortLists : Result :=
  let filled := (List.range 1024).foldl (fun t n => t.add n n) Index.empty
  check "1024 things are not in short lists" <| (List.range 1024).all fun n =>
    (filled.get n).length == 4 && (filled.get n).contains n

/-- Does these instructions. At the start, register `i` is in row `i`, and the first new row is row `next`. -/
private def after (code : List Instr) (next : Nat := 32) : Option Matchmark.Prove.Sat.State :=
  code.foldlM step { Sat.start 32 [] with next }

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
        known s 13 == some 32#32,
    -- `add a2, a0, a1; sub a2, a2, a0`
    check "a sum without its first number is not in the row of the second one" <|
      (after [.reg .add 12#5 10#5 11#5, .reg .sub 12#5 12#5 10#5]).any (·.row 12 == 11),
    -- `add a3, a0, a1; add a3, a3, a2; add a4, a2, a0; add a4, a4, a1`
    check "three numbers in another order are in another row" <|
      (after [.reg .add 13#5 10#5 11#5, .reg .add 13#5 13#5 12#5, .reg .add 14#5 12#5 10#5,
        .reg .add 14#5 14#5 11#5]).any fun s => s.row 13 == s.row 14,
    -- `add a3, a0, a0; add a3, a3, a1; add a4, a0, a1; add a4, a4, a1`
    check "it does not matter which number is added twice" <|
      (after [.reg .add 13#5 10#5 10#5, .reg .add 13#5 13#5 11#5, .reg .add 14#5 10#5 11#5,
        .reg .add 14#5 14#5 11#5]).any fun s => s.row 13 != s.row 14,
    -- `li t0, 3; sll a3, a0, t0; slli a4, a0, 3; add a5, a0, a0; add a5, a5, a5; add a5, a5, a5`
    check "eight times a number is in more than one row" <|
      (after [.imm .add 5#5 0#5 3#32, .reg .sll 13#5 10#5 5#5, .imm .sll 14#5 10#5 3#32, .reg .add 15#5 10#5 10#5,
        .reg .add 15#5 15#5 15#5, .reg .add 15#5 15#5 15#5]).any fun s =>
          s.row 13 == s.row 14 && s.row 14 == s.row 15]

/-- The total of the number in row `x`. -/
private def single (x : Nat) : Nat := 2 ^ (64 * (x + 1))

/-- Row 4095 is the first one that cannot be part of a sum. -/
private def places : List Result := [
    .all <| ((List.range 4095).filter fun x => x % 64 < 2 || 62 ≤ x % 64).map fun x =>
      check s!"row {x} is not found by its total" <|
        Total.ofRow .empty x == some (single x) && Total.find .empty (single x) == some x &&
          (Total.number (single x)).isNone,
    check "row 4095 has a place" <| (Total.ofRow .empty 4095).isNone && (Total.find .empty (single 4095)).isNone,
    -- `xor a3, a0, a1; add a4, a3, a2; add a5, a2, a3; li a6, 7; addi a7, a6, 1`
    check "a number without a place is added twice, or a number that is the same in every run gets lost" <|
      (after [.reg .xor 13#5 10#5 11#5, .reg .add 14#5 13#5 12#5, .reg .add 15#5 12#5 13#5, .lui 16#5 7#32,
        .imm .add 17#5 16#5 1#32] 4095).any fun s =>
          let r := (Array.range 32).map fun i => BitVec.ofNat 32 (i * 2654435761)
          s.row 13 == 4095 && s.row 14 == s.row 15 && s.row 14 != s.row 13 && known s 17 == some 8#32 &&
            match numbers ((fresh 32).having s) r [s.row 14] with
            | .ok all => all.getD (s.row 14) 0#32 == (r[10]! ^^^ r[11]!) + r[12]!
            | .error _ => false]

/-- What a branch does with two numbers that are sums. -/
private def decided (c : Branch) (a b : Word) : Result :=
  let rows := 3 * single 10 + 4294967295 * single 40
  let goes := some (c.eval a b)
  check s!"{repr c} of {a.toNat} and {b.toNat}" <|
    Total.decides c a.toNat b.toNat == goes &&
    Total.decides c (rows + a.toNat) (rows + b.toNat) == (if c == .eq || c == .ne then goes else none) &&
    Total.decides c (rows + a.toNat) (rows + single 40 + b.toNat) == none &&
    Total.decides c (rows + a.toNat) b.toNat == none

/--
`li t0, 20; addi t1, a0, 8; add t2, a0, a1; addi t3, t2, 4; add t4, a0, a0; mv t5, a0; xor a4, a0, a1;
addi a5, a4, 4`
-/
private def origins : Result :=
  check "an address counts from another row" <|
    (after [.imm .add 5#5 0#5 20#32, .imm .add 6#5 10#5 8#32, .reg .add 7#5 10#5 11#5, .imm .add 28#5 7#5 4#32,
      .reg .add 29#5 10#5 10#5, .imm .add 30#5 10#5 0#32, .reg .xor 14#5 10#5 11#5, .imm .add 15#5 14#5 4#32]).any
      fun s =>
        let itself (i : Nat) := (i, s.row i, 0#32)
        [(0, 0, 0#32), (5, 0, 20#32), (6, 10, 8#32), itself 7, itself 28, itself 29, (30, 10, 0#32), itself 14,
          itself 15, (31, 31, 0#32)].all fun (i, right) => Total.origin s.sums (s.row i) == right

/--
A number as a sum of what the registers hold at first. Entry `i` says how many times register `i` is added.
Entry 0 is a constant, as `x0` adds nothing.
-/
private abbrev Sum := Array Word

private def constant (c : Word) : Sum := (Array.replicate 32 0#32).set! 0 c

/-- What register `i` holds at first. -/
private def alone (i : Nat) : Sum := if i = 0 then constant 0#32 else (constant 0#32).set! i 1#32

/-- What an instruction in made-up code gives. It only shifts by constants. -/
private def combined (op : Op) (x y : Sum) : Sum :=
  match op with
  | .add => x.zipWith (· + ·) y
  | .sub => x.zipWith (· - ·) y
  | _ => x.map fun n : Word => n <<< (y[0]!.toNat % 32)

/--
Twelve instructions that add, subtract and shift to the left. They have four registers, so the same sum often
turns up again.
-/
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
    let shift := if (n / 65536).testBit 0 then Op.sll else op
    let c := constants.getD (n / 8 % 8) 0#32
    let i := match n / 64 % 8 with
      | 0 => .lui (reg n) c
      | 1 | 2 | 3 => .reg op (reg n) (reg (n / 512)) (reg (n / 2048))
      | _ => .imm shift (reg n) (reg (n / 512)) c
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
  let mut held : Array Sum := (Array.range 32).map alone
  -- every number so far
  let mut seen := held.toList
  for i in madeUp seed do
    let some t := step s i | return some "gives up"
    let (op, rd, x, y) := match i with
      | .reg op rd a b => (op, rd, held[a.toNat]!, held[b.toNat]!)
      | .imm op rd a c => (op, rd, held[a.toNat]!, constant c)
      | .lui rd c => (.add, rd, constant c, constant 0#32)
      | _ => (.add, 0#5, constant 0#32, constant 0#32)
    let result := combined op x y
    let known := (result.toList.drop 1).all (· == 0#32)
    if (t.families.length != s.families.length) != !(known || seen.contains result) then
      return some s!"{repr i}: clauses are missing or not needed"
    s := t
    regs := exec regs i
    held := held.set! rd.toNat result
    seen := result :: seen
  let all ← match numbers ((fresh 32).having s) first.toArray ((List.range 32).map s.row) with
    | .ok all => pure all
    | .error e => return some e
  for i in [0:32] do
    if all.getD (s.row i) 0#32 != read regs (.ofNat 5 i) then return some s!"register {i} has another number"
    for j in [0:i] do
      if (s.row i == s.row j) != (held[i]! == held[j]!) then return some s!"the rows of registers {j} and {i}"
  return none

def suite : Suite where
  name := "Step clauses"
  run _ := return Result.all <| [
    .all <| ([.xor, .sub, .slt, .sltu, .rem, .remu] : List Op).map fun op =>
      check s!"{repr op} same row is zero" (match short op 1 1 none none with | some (.number v) => v == 0#32 | _ => false),
    .all <| ([.and, .or] : List Op).map fun op =>
      check s!"{repr op} same row stays" (match short op 1 1 none none with | some (.row n) => n == 1 | _ => false),
    check "remainder of zero by itself is zero" (Op.eval .rem 0#32 0#32 == 0#32 && Op.eval .remu 0#32 0#32 == 0#32),
    check "different rows are not simplified" ((short .xor 1 2 none none).isNone),
    .all <| (List.range 33).map fun k =>
      check s!"multiple of 2^{k} marks its low bits" ((Known.multiple 1 (2 ^ k)).zeros == .ofNat 32 (2 ^ k - 1)),
    .all <| ([0, 3, 5, 33, 4294967295] : List Nat).map fun n =>
      check s!"multiple of {n} has no known low bits" ((Known.multiple 1 n).zeros == 0#32)] ++
    shortLists :: origins :: sums ++ places ++ shifts ++ zeroBits ++
    ([Branch.eq, .ne, .lt, .ge, .ltu, .geu].flatMap fun c => special.flatMap fun a => special.map (decided c a)) ++
    ((List.range 1000).map fun seed =>
      let found := wrongSums seed
      check s!"sums {seed}: {found.getD ""}" found.isNone) ++
    (ops.flatMap fun op => special.flatMap fun a => special.flatMap fun b => one op a b) ++
    special.map fun a =>
      let found := wrong (.lui 3#5 a) 5#32 6#32 a [] none true
      check s!"lui {a.toNat}: {found.getD ""}" found.isNone

end Tests.Step
