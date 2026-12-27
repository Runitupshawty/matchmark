/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32

/-!
# What the verdicts mean

A `Claim` names two pieces of code, the inputs that count and the registers that may end up
different, and the memory the code may use. `Claim.Equivalent` and `Claim.Different` are the two statements Matchmark proves.
Both sides start from the same registers and memory. Every byte is compared unless it belongs
only to scratch parts.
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

/-- How a part of memory may be used. -/
inductive Access
  | read | write | scratch
  deriving DecidableEq, Repr

/-- A part starts at a register's initial value plus an offset. -/
structure Part where
  reg : Reg
  offset : Word
  size : Nat
  access : Access
  deriving DecidableEq, Repr

def Part.region (p : Part) (r : Regs) : Region :=
  ⟨read r p.reg + p.offset, p.size, p.access != .read⟩

/-- The question put to Matchmark. -/
structure Claim where
  /-- the first piece of code, as 32-bit instruction words -/
  left : List Word
  /-- the second piece of code -/
  right : List Word
  /-- only inputs that meet all of these conditions count -/
  assume : List Cond
  /-- registers whose final values are not compared -/
  mayDiffer : List Reg
  /-- memory the code may use -/
  memory : List Part := []
  deriving DecidableEq, Repr

def Claim.parts (c : Claim) (r : Regs) : List Region :=
  c.memory.map (·.region r)

/-- Whether this input counts. -/
def Claim.Allows (c : Claim) (r : Regs) : Prop :=
  ∀ cond ∈ c.assume, cond.Holds r

/-- A byte may differ only when at least one part has it and all such parts are scratch. -/
def Claim.mayDifferAt (c : Claim) (r : Regs) (address : Word) : Prop :=
  (∃ p ∈ c.memory, (p.region r).Has address 1) ∧
  ∀ p ∈ c.memory, (p.region r).Has address 1 → p.access = .scratch

/-- Both return to the same place, with the same compared registers and bytes. -/
def Claim.Agree (c : Claim) (r : Regs) (a b : Exit) : Prop :=
  a.target = b.target ∧ (∀ i : Reg, i ∉ c.mayDiffer → read a.regs i = read b.regs i) ∧
    ∀ address, ¬ c.mayDifferAt r address → a.mem address = b.mem address

/--
The code behaves the same: for every input that counts, both pieces return and agree. At least one
input must count, so impossible conditions prove nothing.
-/
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ r, c.Allows r
  sameResult : ∀ s, c.Allows s.regs →
    ∃ a b, Returns c.left (c.parts s.regs) a 0 s ∧ Returns c.right (c.parts s.regs) b 0 s ∧ c.Agree s.regs a b

/--
There is an input that counts, on which both pieces return and disagree. Both return to a multiple of
four, so that processors without compressed instructions can do this too.
-/
def Claim.Different (c : Claim) : Prop :=
  ∃ s a b, c.Allows s.regs ∧ Returns c.left (c.parts s.regs) a 0 s ∧ Returns c.right (c.parts s.regs) b 0 s ∧
    a.Aligned ∧ b.Aligned ∧ ¬ c.Agree s.regs a b

/-- No claim can get both verdicts. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨r, a, b, hr, ha, hb, _, _, hn⟩
  obtain ⟨a', b', ha', hb', hab⟩ := h.sameResult r hr
  cases ha.unique ha'
  cases hb.unique hb'
  exact hn hab

end Matchmark
