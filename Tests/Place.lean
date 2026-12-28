/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Place
import Tests.Suite

/-!
What `Paths` makes new rows for, and that it does not make them twice.

With numbers in the first rows, the clauses say bit by bit which numbers are in the others. There has to be just one
number for each row, and it has to be the one that the row was made for.
-/

set_option autoImplicit false

namespace Tests.Place

open Matchmark Matchmark.Prove.Sat RV32

private def bit (b : Bool) : Word := if b then 1#32 else 0#32

/-- What is known of the numbers in the rows: the bits that are one in `there`. `number` has their values. -/
private structure Bits where
  there : Array Word
  number : Array Word

/--
For each `i`, what is known of the literal for clause `i` of a family: whether it is open, and whether it is true.
Beyond the last bit of a row it is false.
-/
private def Bits.look (s : Bits) (l : Lit) (moving : Bool) : Word × Word :=
  let there := s.there.getD l.row 0#32
  let number := s.number.getD l.row 0#32
  let true' := there &&& if l.value then number else ~~~number
  if moving then (~~~there >>> l.bit, true' >>> l.bit)
  else (if there.getLsbD l.bit then 0#32 else 0xffffffff#32, if true'.getLsbD l.bit then 0xffffffff#32 else 0#32)

/-- The clauses of a family in which no literal is true, and those with an open one, and with two. -/
private def Bits.count (s : Bits) (f : Family) : Word × Word × Word :=
  let all := f.fixed.map (s.look · false) ++ f.moving.map (s.look · true)
  let (none', once, twice) := all.foldl (init := (0xffffffff#32 >>> (32 - f.count), 0#32, 0#32))
    fun (none', once, twice) (open', true') => (none' &&& ~~~true', once ||| open', twice ||| once &&& open')
  (none', once, twice)

/-- Where all literals of a clause are false but one, that one has to be true. -/
private def Bits.fill (s : Bits) (f : Family) : Bits := Id.run do
  let (none', once, twice) := s.count f
  let forced := none' &&& once &&& ~~~twice
  if forced == 0#32 then return s
  let mut s := s
  for (l, moving) in f.fixed.map (·, false) ++ f.moving.map (·, true) do
    let here := forced &&& (s.look l moving).1
    if here != 0#32 then
      let bits := if moving then here <<< l.bit else 1#32 <<< l.bit
      s := { there := s.there.modify l.row (· ||| bits)
             number := if l.value then s.number.modify l.row (· ||| bits) else s.number }
  return s

/--
The numbers in all rows, worked out from the clauses alone. Those in the first rows are given. It is an error if a
clause is false, or if a bit in a clause or in one of the rows `whole` could be zero or one: the solver could put a
wrong number there.
-/
def numbers (s : Paths) (start : Array Word) (whole : List Nat) : Except String (Array Word) := do
  let rest := Array.replicate (s.next - start.size) 0#32
  let mut found : Bits := { there := start.map (fun _ => 0xffffffff#32) ++ rest, number := start ++ rest }
  for k in s.known do
    let there := found.there.getD k.row 0#32
    let number := found.number.getD k.row 0#32
    if there &&& (number &&& k.zeros ||| ~~~number &&& k.ones) != 0#32 then throw "a known number is another one"
    found := { there := found.there.modify k.row (· ||| k.zeros ||| k.ones)
               number := found.number.modify k.row (· ||| k.ones) }
  -- the newest clauses come first, and each round gets a carry at least one bit further
  let families := s.families.reverse
  for _ in [0:32 * s.next] do
    let next := families.foldl Bits.fill found
    if next.there == found.there then break
    found := next
  for f in families do
    let (none', once, _) := found.count f
    if none' &&& ~~~once != 0#32 then throw "a clause is false"
    if once &&& 0xffffffff#32 >>> (32 - f.count) != 0#32 then throw "a row can hold another number"
  if whole.any (found.there.getD · 0#32 != 0xffffffff#32) then throw "nothing says which number a row holds"
  return found.number

/-- Nothing but the first rows, whose numbers are given. -/
def fresh (rows : Nat) : Paths :=
  { places := [], turns := .empty, next := rows, families := [], known := [], results := .empty, sums := .empty,
    facts := .empty }

/-- The clauses leave one number for each row, and `holds` is true of these numbers. -/
private def right (s : Paths) (start : Array Word) (holds : (Nat → Word) → Bool) : Bool :=
  match numbers s start [] with
  | .ok all => holds (all.getD · 0#32)
  | .error _ => false

/-- Asked twice: the same answer, and nothing new for it. -/
private def again {α : Type} [BEq α] (first second : α × Paths) : Bool :=
  first.1 == second.1 && first.2.next == second.2.next &&
    first.2.families.length == second.2.families.length &&
    first.2.facts.all.length == second.2.facts.all.length

private def equality (n : Nat) : Bool :=
  let x : Word := .ofNat 32 (n * 2654435761)
  let y : Word := match n % 3 with
    | 0 => x
    | 1 => x ^^^ 1#32 <<< (n % 32)
    | _ => .ofNat 32 (n * 1234567 + 17)
  let first := (fresh 2).equal 0 1
  let (l, s) := first
  right s #[x, y] (l.eval · == (x == y)) && again first (s.equal 0 1) && again first (s.equal 1 0)

private def both (n : Nat) : Bool :=
  let a : Lit := ⟨0, 0, n.testBit 0⟩
  let b : Lit := ⟨1, 0, n.testBit 1⟩
  let start := #[bit (n.testBit 2), bit (n.testBit 3)]
  let first := (fresh 2).both a b
  let (l, s) := first
  right s start (fun rows => l.eval rows == (a.eval rows && b.eval rows)) &&
    again first (s.both a b) && again first (s.both b a) && (s.both a b.flip).1 != l

private def choice (n : Nat) : Bool :=
  let c : Lit := ⟨0, 0, n.testBit 0⟩
  let start := #[bit (n.testBit 1), .ofNat 32 (n * 2654435761), .ofNat 32 (n * 1234567 + 17)]
  let first := (fresh 3).choose c 1 2
  let (w, s) := first
  right s start (fun rows => rows w == rows (if c.eval rows then 1 else 2)) &&
    -- the condition turned around, and the two rows in the other order
    again first (s.choose c 1 2) && again first (s.choose c.flip 2 1) &&
    (s.choose c 2 1).1 != w &&
    -- there is nothing to choose
    again (1, s) (s.choose c 1 1)

/-- Two ways meet. The first two parted at one branch, and the third has nothing to do with them. -/
private def either (n : Nat) : Bool :=
  let guard : Lit := ⟨0, 0, n.testBit 0⟩
  let c : Lit := ⟨1, 0, n.testBit 1⟩
  let third : Lit := ⟨2, 0, n.testBit 2⟩
  let start := #[bit (n.testBit 3), bit (n.testBit 4), bit (n.testBit 5)]
  let (no, s) := (fresh 3).both guard c.flip
  let (yes, s) := s.both guard c
  let meet (s : Paths) (g h : Lit) := match s.either g h with
    | (chosen, one, s) => ((chosen, one), s)
  let ((chosen, one), t) := meet s yes third
  again ((c, guard), s) (meet s yes no) && again ((c.flip, guard), s) (meet s no yes) &&
    right t start (fun rows => one.eval rows == (yes.eval rows || third.eval rows) &&
      (!one.eval rows || (if chosen.eval rows then yes else third).eval rows)) &&
    again ((chosen.flip, one), t) (meet t third yes)

def suite : Suite where
  name := "Place clauses"
  run _ := return Result.all <| (List.range 256).flatMap fun n =>
    [check s!"equality {n}" (equality n), check s!"both {n}" (both n), check s!"choice {n}" (choice n),
      check s!"either {n}" (either n)]

end Tests.Place
