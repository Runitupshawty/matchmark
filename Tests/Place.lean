/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Place
import Tests.Suite

/-!
What `Paths` makes new rows for, and that it does not make them twice.

What a row was made for says which number belongs there. With these numbers all clauses have to be true.
With another number in just one of the rows, some clause has to be false.
-/

set_option autoImplicit false

namespace Tests.Place

open Matchmark Matchmark.Prove.Sat RV32

/-- New rows, and what belongs there if the rows before them hold certain numbers. -/
private structure Made where
  first : Nat
  hold : (Nat → Word) → List Word

private def bit (b : Bool) : Word := if b then 1#32 else 0#32

/-- The numbers in all rows. Those in the first rows are given. -/
def numbers (s : Paths) (start : Array Word) : Array Word := Id.run do
  let made : List Made :=
    s.constants.all.map (fun c => ⟨c.row, fun _ => [c.value]⟩) ++
    s.results.all.map (fun d => ⟨d.z, fun rows => opRows d.op (rows d.x) (rows d.y)⟩) ++
    s.facts.all.map fun
      | .equal x y z => ⟨z - 1, fun rows => [rows x ^^^ rows y, bit (rows x == rows y)]⟩
      | .both a b out => ⟨out.row, fun rows => [bit (a.eval rows && b.eval rows)]⟩
      | .choice c x y w => ⟨w, fun rows => [if c.eval rows then rows x else rows y]⟩
  let mut all := start ++ Array.replicate (s.next - start.size) 0#32
  -- a row is made after those that it depends on
  for m in made.mergeSort fun a b => a.first ≤ b.first do
    for (v, j) in (m.hold (all.getD · 0#32)).zipIdx do
      all := all.set! (m.first + j) v
  return all

/-- Whether all clauses are true of these numbers. -/
def satisfied (s : Paths) (all : Array Word) : Bool :=
  let rows (q : Nat) : Word := all.getD q 0#32
  (s.families.all fun f => (List.range f.count).all fun i =>
    f.fixed.any (·.eval rows) ||
      f.moving.any fun l => l.bit + i < 32 && (rows l.row).getLsbD (l.bit + i) == l.value) &&
  s.known.all fun k => rows k.row &&& k.zeros == 0#32 && rows k.row &&& k.ones == k.ones

/--
The rows made for a constant, a result or a fact in which no clause notices a changed bit. There should be
none, because the solver could put a wrong number there. `pick` says which bit is changed.
-/
def loose (s : Paths) (all : Array Word) (pick : Nat) : List Nat :=
  let facts := s.facts.all.flatMap fun
    -- where a row says yes or no, only its lowest bit means something
    | .equal _ _ z => [(z - 1, 32), (z, 1)]
    | .both _ _ out => [(out.row, 1)]
    | .choice _ _ _ w => [(w, 32)]
  let numbers := s.constants.all.map (·.row) ++ s.results.all.map (·.z)
  let rows := numbers.eraseDups.map (·, 32) ++ facts
  let changed (q bits : Nat) := all.set! q (all.getD q 0#32 ^^^ 1#32 <<< (pick % bits))
  (rows.filter fun (q, bits) => satisfied s (changed q bits)).map (·.1)

/-- Nothing but the first rows, whose numbers are given. -/
def fresh (rows : Nat) : Paths :=
  { places := [], next := rows, families := [], known := [], results := .empty, constants := .empty,
    sums := .empty, facts := .empty }

/-- All clauses are true of the right numbers, and only of them. -/
private def right (s : Paths) (start : Array Word) (pick : Nat) : Bool :=
  let all := numbers s start
  satisfied s all && (loose s all pick).isEmpty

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
  right s #[x, y] n && l.eval ((numbers s #[x, y]).getD · 0#32) == (x == y) &&
    again first (s.equal 0 1) && again first (s.equal 1 0)

private def both (n : Nat) : Bool :=
  let a : Lit := ⟨0, 0, n.testBit 0⟩
  let b : Lit := ⟨1, 0, n.testBit 1⟩
  let start := #[bit (n.testBit 2), bit (n.testBit 3)]
  let first := (fresh 2).both a b
  let (l, s) := first
  let rows := ((numbers s start).getD · 0#32)
  right s start n && l.eval rows == (a.eval rows && b.eval rows) &&
    again first (s.both a b) && again first (s.both b a) && (s.both a b.flip).1 != l

private def choice (n : Nat) : Bool :=
  let c : Lit := ⟨0, 0, n.testBit 0⟩
  let start := #[bit (n.testBit 1), .ofNat 32 (n * 2654435761), .ofNat 32 (n * 1234567 + 17)]
  let first := (fresh 3).choose c 1 2
  let (w, s) := first
  let rows := ((numbers s start).getD · 0#32)
  right s start n && rows w == rows (if c.eval rows then 1 else 2) &&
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
  let rows := ((numbers t start).getD · 0#32)
  again ((c, guard), s) (meet s yes no) && again ((c.flip, guard), s) (meet s no yes) &&
    right t start n && one.eval rows == (yes.eval rows || third.eval rows) &&
    (!one.eval rows || (if chosen.eval rows then yes else third).eval rows) &&
    again ((chosen.flip, one), t) (meet t third yes)

def suite : Suite where
  name := "Place clauses"
  run := return Result.all <| (List.range 256).flatMap fun n =>
    [check s!"equality {n}" (equality n), check s!"both {n}" (both n), check s!"choice {n}" (choice n),
      check s!"either {n}" (either n)]

end Tests.Place
