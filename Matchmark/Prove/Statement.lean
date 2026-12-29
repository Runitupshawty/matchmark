/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Loops

/-!
# A connecting statement

What is true of two loops each time both are at their start: the number of rounds, values of registers, and
registers that are the same on both sides. `InStep` finds such a statement from test runs, and both proofs of loops
in step rest on it.

Rounds that go `c1` to `c2` are counted in *steps*: in a step, the left loop goes `c1` rounds and the right one `c2`.

A loop that adds up words from the first to the last and one that does it from the last to the first have no sum in
common on the way. A statement can name the two sums themselves: that of the first `k` words, and that of the last `k`.
Both are `wordsSum` of the same words when all steps are done.
-/

set_option autoImplicit false

namespace Matchmark.Prove.InStep

open RV32

/-- What changes from step to step and is the same for both sides. -/
inductive Count
  /-- `k`, the steps done -/
  | done
  /-- the sum of the first `k` words -/
  | forward
  /-- the sum of the last `k` words -/
  | backward
  deriving DecidableEq, Repr

/-- The number for each `Count` at one time. -/
abbrev Now := Count → Word

/-- A value from the registers at the start, `k`, the steps done, and the sums of the first and the last `k` words. -/
inductive Expr
  | reg (r : Reg)
  | count (c : Count)
  | const (w : Word)
  | op (o : Op) (a b : Expr)
  /-- `o` on `a` and a number in the instruction -/
  | imm (o : Op) (a : Expr) (w : Word)
  deriving DecidableEq, Repr

def Expr.eval (s : Regs) (now : Now) : Expr → Word
  | .reg r => read s r
  | .count c => now c
  | .const w => w
  | .op o a b => o.eval (a.eval s now) (b.eval s now)
  | .imm o a w => o.eval (a.eval s now) w

/-- A number times a value. -/
structure Term where
  factor : Word := 1#32
  value : Expr
  deriving DecidableEq, Repr

/-- A value at the start of the loop: a sum of numbers times registers at the start of the code or values that the code
in front of the loop calculates, a constant, and numbers times `k`, the steps done, and times the sums of the first and
of the last `k` words. -/
structure Linear where
  terms : List Term := []
  constant : Word := 0#32
  perRound : Word := 0#32
  forward : Word := 0#32
  backward : Word := 0#32
  deriving DecidableEq, Repr

def Linear.eval (v : Linear) (s : Regs) (now : Now) : Word :=
  v.terms.foldl (fun sum t => sum + t.factor * t.value.eval s now) 0#32 + v.constant + v.perRound * now .done +
    v.forward * now .forward + v.backward * now .backward

/-- Whether the value has a sum of words in it. -/
def Linear.sums (v : Linear) : Bool := v.forward != 0#32 || v.backward != 0#32

/-- One part of a connecting statement. -/
inductive Fact
  /-- a register on one side has this value -/
  | linear (right : Bool) (reg : Reg) (value : Linear)
  /-- a register on the left holds what one on the right holds -/
  | same (left right : Reg)
  deriving DecidableEq, Repr

def Fact.Holds (f : Fact) (s : Regs) (now : Now) (l r : Regs) : Bool :=
  match f with
  | .linear false reg v => read l reg == v.eval s now
  | .linear true reg v => read r reg == v.eval s now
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
  /-- the address of the first word, if a fact has a sum of words in it. Word number `i` is at `4 * i` from there, and
  there is one for each step. -/
  words : Option Linear := none
  deriving Repr

/--
Whether the conditions say that the number in the register `rounds` is a multiple of `2 ^ shift`, so that it can be the
number of steps times that.
-/
def Statement.whole (assume : List Cond) (st : Statement) : Bool :=
  Nat.blt st.shift 32 && (Nat.beq st.shift 0 || assume.any fun
    | .multipleOf r n => r == st.rounds && Nat.beq (n % 2 ^ st.shift) 0
    | _ => false)

/-- The sum of the first `count` words that the statement is about. -/
def Statement.sum (st : Statement) (s : State) (count : Nat) : Word :=
  match st.words with
  | some first => wordsSum s.mem (first.eval s.regs fun _ => 0#32) count
  | none => 0#32

/-- The numbers that the facts use when `k` steps are done and `n` are left. -/
def Statement.now (st : Statement) (s : State) (k : Word) (n : Nat) : Now
  | .done => k
  | .forward => st.sum s k.toNat
  | .backward => st.sum s (k.toNat + n) - st.sum s n

theorem Statement.sum_zero (st : Statement) (s : State) : st.sum s 0 = 0#32 := by
  unfold Statement.sum
  split
  · exact wordsSum_zero ..
  · rfl

/-- With no step done, all numbers are zero. -/
theorem Statement.now_zero (st : Statement) (s : State) (n : Nat) (c : Count) : st.now s 0#32 n c = 0#32 := by
  cases c <;> simp [Statement.now, Statement.sum_zero]

/-- What the statement says when both loops are at their start with `n` steps left: `k` steps are done. -/
def Statement.Holds (st : Statement) (s : State) (n : Nat) (l r : State) : Prop :=
  ∃ k : Word, 2 ^ st.shift * (k.toNat + n) = (read s.regs st.rounds).toNat ∧ l.mem = r.mem ∧
    (st.sameMemory = false → l.mem = s.mem) ∧
    (∀ f ∈ st.facts, f.Holds s.regs (st.now s k n) l.regs r.regs = true) ∧
    (∀ x, x ∉ st.leftWritten → read l.regs x = read s.regs x) ∧
    (∀ x, x ∉ st.rightWritten → read r.regs x = read s.regs x)

end Matchmark.Prove.InStep
