/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Place
import Tests.Suite

set_option autoImplicit false
namespace Tests.Place
open Matchmark.Prove.Sat

private def satisfies (rows : Nat → BitVec 32) (f : Family) : Bool :=
  (List.range f.count).all fun i =>
    f.fixed.any (fun l => l.eval rows) ||
    f.moving.any (fun l => (rows l.row).getLsbD (l.bit + i) == l.value)

private def put (rows : Nat → BitVec 32) (n : Nat) (v : BitVec 32) : Nat → BitVec 32 :=
  fun i => if i == n then v else rows i

private def flipBit (v : BitVec 32) (i : Nat) : BitVec 32 := v ^^^ ((1#32) <<< i)

private def equality (n : Nat) : Bool := Id.run do
  let x : BitVec 32 := .ofNat 32 (n * 2654435761)
  let y : BitVec 32 := if n % 3 == 0 then x else .ofNat 32 (n * 1234567 + 17)
  let rows := put (put (put (put (fun _ => 0) 0 x) 1 y) 2 (x ^^^ y)) 3 (if x == y then 1 else 0)
  let fs := equalFamilies 0 1 2
  let good := fs.all (satisfies rows)
  let badXor := put rows 2 (flipBit (rows 2) (n % 32))
  let badEqual := put rows 3 (flipBit (rows 3) 0)
  return good && !(fs.all (satisfies badXor)) && !(fs.all (satisfies badEqual))

private def splitCase (n : Nat) : Bool := Id.run do
  let p : Place := ⟨0, ⟨0, 0, n % 2 == 0⟩, id⟩
  let c : Lit := ⟨1, 0, n % 4 < 2⟩
  let base : Nat → BitVec 32 := fun i => if i == 0 then .ofNat 32 (n / 4 % 2) else .ofNat 32 (n / 8 % 2)
  let a := p.guard.eval base && c.eval base
  let b := p.guard.eval base && !c.eval base
  let rows := put (put base 10 (if a then 1 else 0)) 11 (if b then 1 else 0)
  let fs := (p.split c 3 4 10).2.2
  return fs.all (satisfies rows) &&
    !(fs.all (satisfies (put rows 10 (flipBit (rows 10) 0)))) &&
    !(fs.all (satisfies (put rows 11 (flipBit (rows 11) 0))))

private def joinCase (n : Nat) : Bool := Id.run do
  let p : Place := ⟨7, ⟨0, 0, true⟩, fun i => 2 + i⟩
  let q : Place := ⟨7, ⟨1, 0, true⟩, fun i => if i % 3 == 0 then 2 + i else 34 + i⟩
  let base : Nat → BitVec 32 := fun i =>
    if i == 0 then .ofNat 32 (n % 2) else
    if i == 1 then .ofNat 32 (n / 2 % 2) else .ofNat 32 (n * 1234567 + i * 76543)
  let vals := p.joinRows q base
  let rows : Nat → BitVec 32 := fun i => if i < 100 then base i else vals.getD (i - 100) 0
  let fs := (p.join q 100).2
  let good := fs.all (satisfies rows)
  let badGuard := put rows 100 (flipBit (rows 100) 0)
  let j := 1 + n % (vals.length - 1)
  let badRow := put rows (100 + j) (flipBit (rows (100 + j)) (n % 32))
  return good && !(fs.all (satisfies badGuard)) && !(fs.all (satisfies badRow))

def suite : Suite where
  name := "Place clauses"
  run := do
    return Result.all ((List.range 256).flatMap fun n =>
      [check s!"equality {n}" (equality n), check s!"split {n}" (splitCase n),
       check s!"join {n}" (joinCase n)])

end Tests.Place
