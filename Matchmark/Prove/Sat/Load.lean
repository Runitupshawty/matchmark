/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean.Elab.Command
import Matchmark.Prove.Sat.Check

/-!
# From a file with steps to a proof

A proof can have thousands of steps. Lean takes much too long to read that many as source text, so
a draft reads them from a file with `load_steps`. This makes one term of them all.

In the term, what a step comes to is computed once and gets a name, so that later steps can use it.
But one name for each step would mean thousands of names inside each other, and Lean's kernel runs
out of stack long before that. So the steps are divided into halves again and again. All clauses of
the first half get one name together, as pairs of pairs, and the second half can use it. A proof with
30,000 steps then has at most 15 names inside each other.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open Lean Elab Command

namespace Load

/-- A clause that a step uses. -/
inductive Use
  /-- a clause of the problem -/
  | given (f i : Nat)
  /-- what an earlier step came to; the first one is number 0 -/
  | derived (step : Nat)
  deriving Inhabited

/-- A step: the clause to start with, and those to resolve it with, each with its literal. -/
structure Step where
  first : Use
  rest : Array (Use × Nat) := #[]
  deriving Inhabited

/-- Reads a line that `Cnf.steps` wrote. -/
def Step.read (line : String) : Option Step := do
  let use : List String → Option (Use × List String)
    | "b" :: f :: i :: rest => return (.given (← f.toNat?) (← i.toNat?), rest)
    | "d" :: k :: rest => return (.derived ((← k.toNat?) - 1), rest)
    | _ => none
  let (first, rest) ← use (line.splitOn " ")
  let mut step := { first }
  let mut left := rest
  repeat
    if left.isEmpty then break
    let (clause, literal :: others) ← use left | none
    step := { step with rest := step.rest.push (clause, ← literal.toNat?) }
    left := others
  return step

/-- What is the same everywhere in the term: the problem, and the steps. -/
structure Loader where
  base : Expr
  known : Expr
  steps : Array Step

/-- A name for what `count` steps from `start` on came to. There are `level` names around it. -/
structure Bound where
  start : Nat
  count : Nat
  level : Nat

namespace Loader

variable (l : Loader)

/-- One of the functions about derived clauses. -/
def call (function : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp2 (.const function []) l.base l.known) args

/-- The type of what `count` steps come to: a clause, or a pair of what the two halves come to. -/
partial def type (count : Nat) : Expr :=
  if count ≤ 1 then l.call ``Derived #[]
  else mkApp2 (.const ``Prod [0, 0]) (type (count / 2)) (type (count - count / 2))

/-- What step number `step` came to, out of `value`, which is what `count` steps from `start` on did. -/
partial def pick (value : Expr) (start count step : Nat) : Expr :=
  let half := count / 2
  if count ≤ 1 then value
  else if step < start + half then pick (.proj ``Prod 0 value) start half step
  else pick (.proj ``Prod 1 value) (start + half) (count - half) step

/-- A clause that is used below `depth` names, which are the ones in `bound`. -/
def use (bound : List Bound) (depth : Nat) : Use → Expr
  | .given f i => l.call ``Derived.given #[mkRawNatLit f, mkRawNatLit i]
  | .derived step =>
    match bound.find? fun b => b.start ≤ step && step < b.start + b.count with
    | some b => pick (.bvar (depth - 1 - b.level)) b.start b.count step
    -- a step that uses a later one: the kernel will not accept this
    | none => .bvar depth

/-- What a step comes to. Resolutions are made four or two at a time, as long as there are so many. -/
def step (bound : List Bound) (depth number : Nat) (s : Step) : Expr := Id.run do
  let mut clause := l.use bound depth s.first
  let mut left := s.rest.toList
  repeat
    let (function, count) := match left with
      | _ :: _ :: _ :: _ :: _ => (``Derived.resolve₄, 4)
      | _ :: _ :: _ => (``Derived.resolve₂, 2)
      | _ => (``Derived.resolve, 1)
    if left.isEmpty then break
    let args := (left.take count).flatMap fun (r, p) => [l.use bound depth r, mkRawNatLit p]
    clause := l.call function (clause :: args).toArray
    left := left.drop count
  return l.call ``Derived.finish #[clause, mkRawNatLit number]

/-- Goes on with `body` after computing `value`, which is what `count` steps come to. `result` is the type. -/
def bind (count : Nat) (value result body : Expr) : Expr :=
  let go := .lam `clauses (l.type count) body .default
  if count ≤ 1 then l.call ``Derived.force #[result, value, go]
  else mkApp5 (.const ``forcePair []) (l.type (count / 2)) (l.type (count - count / 2)) result value go

/--
What `count` steps from `start` on come to. If `last` is set, then this is only what the last one
comes to, and the last step gets number 0, so that its clause can be empty.
-/
partial def build (last : Bool) (bound : List Bound) (depth start count : Nat) : Expr :=
  if count ≤ 1 then l.step bound depth (if last then 0 else start + 1) l.steps[start]!
  else
    let half := count / 2
    let rest := count - half
    let second := build last (⟨start, half, depth⟩ :: bound) (depth + 1) (start + half) rest
    l.bind half (build false bound depth start half) (l.type (if last then 1 else count)) <|
      if last then second
      else l.bind rest second (l.type count) <|
        mkApp4 (.const ``Prod.mk [0, 0]) (l.type half) (l.type rest) (.bvar 1) (.bvar 0)

end Loader

end Load

/--
`load_steps name problem room "file"` defines `name`, the last clause that the steps in the file come
to, from what `Cnf.steps` wrote for this problem. The type says that the clause follows from the
problem. Its families have to fit into a table with `2 ^ room` places.
-/
elab "load_steps " name:ident problem:term:max room:num file:str : command => do
  let steps ← (← IO.FS.lines file.getString).mapM fun line => do
    let some step := Load.Step.read line | throwError "this line makes no sense: {line}"
    return step
  let type ← liftTermElabM do
    let type ← Term.elabType (← `(Derived (clauses $problem $room) (knownFalse $problem)))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars type
  let mkApp2 _ base known := type | throwError "not the type of a derived clause: {type}"
  let l : Load.Loader := { base, known, steps }
  liftCoreM <| addDecl <| .defnDecl {
    name := (← getCurrNamespace) ++ name.getId, levelParams := [], type
    -- the same number or clause often comes up again
    value := ShareCommon.shareCommon' (l.build true [] 0 0 steps.size)
    hints := .abbrev, safety := .safe }

end Matchmark.Prove.Sat
