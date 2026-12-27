/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32

/-!
# What the verdicts mean

A `Claim` names two pieces of code, the inputs that count and the registers that may end up
different. `Claim.Equivalent` and `Claim.Different` are the two statements Matchmark proves.
Both sides start from the same registers and memory. Memory is not compared: claims provide no
regions yet, so any memory access is outside the model for these claims.
-/

set_option autoImplicit false

namespace Matchmark

open RV32

/-- One condition on a register when the code is entered. -/
inductive Cond
  /-- the register holds exactly this value -/
  | eq (reg : Reg) (value : Word)
  /-- the register is below this value, both read as unsigned numbers -/
  | below (reg : Reg) (value : Word)
  deriving DecidableEq, Repr

/-- Whether the condition holds for these registers. -/
def Cond.Holds (r : Regs) : Cond → Prop
  | .eq reg value => read r reg = value
  | .below reg value => (read r reg).toNat < value.toNat

instance (r : Regs) (c : Cond) : Decidable (c.Holds r) := by
  cases c <;> unfold Cond.Holds <;> infer_instance

/-- The question put to Matchmark. -/
structure Claim where
  /-- the first piece of code, as a list of instructions of 32 or 16 bits -/
  left : List Encoded
  /-- the second piece of code -/
  right : List Encoded
  /-- only inputs that meet all of these conditions count -/
  assume : List Cond
  /-- registers whose final values are not compared -/
  mayDiffer : List Reg
  deriving DecidableEq, Repr

/-- Whether this input counts. -/
def Claim.Allows (c : Claim) (r : Regs) : Prop :=
  ∀ cond ∈ c.assume, cond.Holds r

/-- Both return to the same place, and every compared register holds the same value. -/
def Claim.Agree (c : Claim) (a b : Exit) : Prop :=
  a.target = b.target ∧ ∀ i : Reg, i ∉ c.mayDiffer → read a.regs i = read b.regs i

/--
The code behaves the same: for every input that counts, both pieces return and agree. At least one
input must count, so impossible conditions prove nothing.
-/
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ r, c.Allows r
  sameResult : ∀ s, c.Allows s.regs →
    ∃ a b, Returns c.left [] a 0 s ∧ Returns c.right [] b 0 s ∧ c.Agree a b

/--
There is an input that counts, on which both pieces return and disagree. Both return to a multiple of
four, so that processors without compressed instructions can do this too.
-/
def Claim.Different (c : Claim) : Prop :=
  ∃ s a b, c.Allows s.regs ∧ Returns c.left [] a 0 s ∧ Returns c.right [] b 0 s ∧
    a.Aligned ∧ b.Aligned ∧ ¬ c.Agree a b

/-- No claim can get both verdicts. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨r, a, b, hr, ha, hb, _, _, hn⟩
  obtain ⟨a', b', ha', hb', hab⟩ := h.sameResult r hr
  cases ha.unique ha'
  cases hb.unique hb'
  exact hn hab

end Matchmark
