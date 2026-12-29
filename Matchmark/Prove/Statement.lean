/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# A connecting statement

What is true of two loops each time both are at their start: the number of rounds, values of registers, and
registers that are the same on both sides. `InStep` finds such a statement from test runs, and both proofs of loops
in step rest on it.

Rounds that go `c1` to `c2` are counted in *steps*: in a step, the left loop goes `c1` rounds and the right one `c2`.
-/

set_option autoImplicit false

namespace Matchmark.Prove.InStep

open RV32

/-- A value at the start of the loop: registers at the start of the code times numbers, a constant, and a number
times `k`, the steps done. -/
structure Linear where
  terms : List (Word × Reg) := []
  constant : Word := 0#32
  perRound : Word := 0#32
  deriving DecidableEq, Repr

def Linear.eval (v : Linear) (s : Regs) (k : Word) : Word :=
  v.terms.foldl (fun sum (factor, reg) => sum + factor * read s reg) 0#32 + v.constant + v.perRound * k

/-- One part of a connecting statement. -/
inductive Fact
  /-- a register on one side has this value -/
  | linear (right : Bool) (reg : Reg) (value : Linear)
  /-- a register on the left holds what one on the right holds -/
  | same (left right : Reg)
  deriving DecidableEq, Repr

def Fact.Holds (f : Fact) (s : Regs) (k : Word) (l r : Regs) : Bool :=
  match f with
  | .linear false reg v => read l reg == v.eval s k
  | .linear true reg v => read r reg == v.eval s k
  | .same a b => read l a == read r b

/--
What is true each time both loops are at their start after `k` steps. The registers that a side writes before or
in the loop and that no fact names can hold anything; all other registers are as at the start.
-/
structure Statement where
  /-- the register whose value at the start is the number of steps, times `2 ^ shift` -/
  rounds : Reg
  facts : List Fact
  /-- whether memory is the same on both sides, rather than as at the start on both -/
  sameMemory : Bool
  leftWritten : List Reg
  rightWritten : List Reg
  shift : Nat := 0
  /-- how many rounds each side goes in a step -/
  leftRounds : Nat := 1
  rightRounds : Nat := 1
  deriving Repr

/--
Whether the conditions say that the number in the register `rounds` is a multiple of `2 ^ shift`, so that it can be the
number of steps times that.
-/
def Statement.whole (assume : List Cond) (st : Statement) : Bool :=
  Nat.blt st.shift 32 && (Nat.beq st.shift 0 || assume.any fun
    | .multipleOf r n => r == st.rounds && Nat.beq (n % 2 ^ st.shift) 0
    | _ => false)

/-- What the statement says when both loops are at their start with `n` steps left: `k` steps are done. -/
def Statement.Holds (st : Statement) (s : State) (n : Nat) (l r : State) : Prop :=
  ∃ k : Word, 2 ^ st.shift * (k.toNat + n) = (read s.regs st.rounds).toNat ∧ l.mem = s.mem ∧ r.mem = s.mem ∧
    (∀ f ∈ st.facts, f.Holds s.regs k l.regs r.regs = true) ∧
    (∀ x, x ∉ st.leftWritten → read l.regs x = read s.regs x) ∧
    (∀ x, x ∉ st.rightWritten → read r.regs x = read s.regs x)

end Matchmark.Prove.InStep
