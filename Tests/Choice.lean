/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Choice

set_option autoImplicit false

namespace Tests.Choice
open Matchmark.Prove.Sat

private def satisfies (rows : Nat → BitVec 32) (f : Family) : Bool :=
  (List.range f.count).all fun i =>
    f.fixed.any (fun l => l.eval rows) ||
    f.moving.any (fun l => ((rows l.row).getLsbD (l.bit + i)) == l.value)

private def bitRows (a b c : Bool) : Nat → BitVec 32 := fun n =>
  if n == 0 then (if a then 1 else 0) else
  if n == 1 then (if b then 1 else 0) else (if c then 1 else 0)

private def values : List Bool := [false, true]

-- Check every input, output and sign, including incorrect outputs.
example : values.all (fun a => values.all fun b => values.all fun c =>
    values.all fun sa => values.all fun sb => values.all fun so =>
    [false, true].all fun isAnd =>
      let g : Lit := ⟨0, 0, sa⟩
      let h : Lit := ⟨1, 0, sb⟩
      let out : Lit := ⟨2, 0, so⟩
      let rows := bitRows a b c
      ((bitBothFamilies isAnd g h out).all (satisfies rows)) ==
        (out.eval rows == (if isAnd then g.eval rows && h.eval rows else g.eval rows || h.eval rows))) = true := by
  decide

-- The guard may be negative; wrong rows must fail for either choice.
example : values.all (fun guard => values.all fun x => values.all fun y =>
    values.all fun w => values.all fun sign =>
      let rows : Nat → BitVec 32 := fun n =>
        if n == 0 then (if guard then 1 else 0) else
        if n == 1 then (if x then 1 else 0) else
        if n == 2 then (if y then 1 else 0) else (if w then 1 else 0)
      let g : Lit := ⟨0, 0, sign⟩
      ((choiceFamilies g 1 2 3).all (satisfies rows)) ==
        (w == if g.eval rows then x else y)) = true := by
  decide

end Tests.Choice
