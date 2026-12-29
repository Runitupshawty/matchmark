/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32

/-!
# A connecting statement

What is true of two loops each time both are at their start: the number of rounds, values of registers, and
registers that are the same on both sides. `InStep` finds such a statement from test runs, and both proofs of loops
in step rest on it.
-/

set_option autoImplicit false

namespace Matchmark.Prove.InStep

open RV32

/-- A value at the start of the loop: registers at the start of the code times numbers, a constant, and a number
times `k`, the rounds done. -/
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
What is true each time both loops are at their start after `k` rounds. The registers that a side writes before or
in the loop and that no fact names can hold anything; all other registers are as at the start.
-/
structure Statement where
  /-- the register whose value at the start is the number of rounds -/
  rounds : Reg
  facts : List Fact
  /-- whether memory is the same on both sides, rather than as at the start on both -/
  sameMemory : Bool
  leftWritten : List Reg
  rightWritten : List Reg
  deriving Repr

/-- What the statement says when both loops are at their start with `n` rounds left: `k` rounds are done. -/
def Statement.Holds (st : Statement) (s : State) (n : Nat) (l r : State) : Prop :=
  ∃ k : Word, k.toNat + n = (read s.regs st.rounds).toNat ∧ l.mem = s.mem ∧ r.mem = s.mem ∧
    (∀ f ∈ st.facts, f.Holds s.regs k l.regs r.regs = true) ∧
    (∀ x, x ∉ st.leftWritten → read l.regs x = read s.regs x) ∧
    (∀ x, x ∉ st.rightWritten → read r.regs x = read s.regs x)

end Matchmark.Prove.InStep
