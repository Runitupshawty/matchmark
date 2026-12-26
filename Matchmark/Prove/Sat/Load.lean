/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean.Elab.Command
import Matchmark.Prove.Sat.Resolution

/-!
# Reading steps from a file

A proof can have thousands of steps. Lean takes much too long to read that many as source text, so
a draft reads them from a file with `load_steps`.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open Lean Elab Command

private def number (text : String) : Expr := mkRawNatLit (text.toNat?.getD 0)

/-- A chain, from the words of a line after the first one. `soFar` is what they add to. -/
private def chain (soFar : Option Expr) (words : List String) : Option Expr :=
  match soFar, words with
  | none, "b" :: f :: i :: rest =>
    chain (some (mkApp2 (.const ``Chain.base []) (number f) (number i))) rest
  | none, "d" :: k :: rest => chain (some (mkApp (.const ``Chain.derived []) (number k))) rest
  | some c, "b" :: f :: i :: p :: rest =>
    chain (some (mkApp4 (.const ``Chain.withBase []) (number f) (number i) (number p) c)) rest
  | some c, "d" :: k :: p :: rest =>
    chain (some (mkApp3 (.const ``Chain.withDerived []) (number k) (number p) c)) rest
  | some c, [] => some c
  | _, _ => none

/--
All steps after each other, as a balanced tree: Lean's kernel nests its work as deep as the tree.
-/
private def balanced (steps : Array Expr) (start count : Nat) : Expr :=
  if h : count ≤ 1 then steps.getD start default
  else mkApp2 (.const ``Proof.seq []) (balanced steps start (count / 2))
    (balanced steps (start + count / 2) (count - count / 2))
termination_by count

/-- `load_steps name "file"` defines `name : Proof` from a file that `Cnf.steps` made. -/
elab "load_steps " name:ident file:str : command => do
  let steps ← (← IO.FS.lines file.getString).mapM fun line => do
    let k :: rest := line.splitOn " " | throwError "an empty line"
    let some c := chain none rest | throwError "this line makes no sense: {line}"
    return mkApp2 (.const ``Proof.one []) (number k) c
  liftCoreM <| addDecl <| .defnDecl {
    name := (← getCurrNamespace) ++ name.getId, levelParams := [], type := .const ``Proof []
    -- the same number or clause often comes up again
    value := ShareCommon.shareCommon' (balanced steps 0 steps.size)
    hints := .abbrev, safety := .safe }

end Matchmark.Prove.Sat
