/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Armv6M

/-! The inputs and verdicts for Armv6-M code. -/
set_option autoImplicit false
namespace Matchmark.Armv6M

inductive Flag
  | n | z | c | v
  deriving DecidableEq, Repr

def Flag.read (f : Flag) (flags : Flags) : Bool :=
  match f with
  | .n => flags.n | .z => flags.z | .c => flags.c | .v => flags.v

inductive Cond
  | eq (reg : Reg) (value : Word)
  | below (reg : Reg) (value : Word)
  | bit (reg : Reg) (index : Fin 32) (value : Bool)
  | flag (flag : Flag) (value : Bool)
  deriving DecidableEq, Repr

def Cond.Holds (s : State) : Cond → Prop
  | .eq reg value => s.regs reg = value
  | .below reg value => (s.regs reg).toNat < value.toNat
  | .bit reg index value => (s.regs reg).getLsbD index.val = value
  | .flag f value => f.read s.flags = value

instance (s : State) (c : Cond) : Decidable (c.Holds s) := by
  cases c <;> unfold Cond.Holds <;> infer_instance

structure Claim where
  left : List (BitVec 16)
  right : List (BitVec 16)
  assume : List Cond
  mayDiffer : List Reg
  compareFlags : Bool
  /-- Both pieces of code start at a multiple of four. -/
  align : Bool := false
  deriving DecidableEq, Repr

def Claim.Allows (c : Claim) (s : State) : Prop :=
  ∀ cond ∈ c.assume, cond.Holds s

def Claim.Agree (c : Claim) (a b : Exit) : Prop :=
  a.target = b.target ∧
    (∀ i : Reg, i ∉ c.mayDiffer → a.state.regs i = b.state.regs i) ∧
    (c.compareFlags = true → a.state.flags = b.state.flags)

structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ s, c.Allows s
  sameResult : ∀ s, c.Allows s →
    ∃ a b, Returns c.left c.align a 0 s ∧ Returns c.right c.align b 0 s ∧ c.Agree a b

def Claim.Different (c : Claim) : Prop :=
  ∃ s a b, c.Allows s ∧ Returns c.left c.align a 0 s ∧ Returns c.right c.align b 0 s ∧ ¬ c.Agree a b

theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨s, a, b, hs, ha, hb, hn⟩
  obtain ⟨a', b', ha', hb', hab⟩ := h.sameResult s hs
  cases ha.unique ha'
  cases hb.unique hb'
  exact hn hab
end Matchmark.Armv6M
