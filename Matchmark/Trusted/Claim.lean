/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32

/-!
# What the verdicts mean

A `Claim` names two pieces of code, the inputs that count, the memory that the code may use, the bytes of
memory whose numbers are given, and the registers that may end up different. `Claim.Equivalent` and
`Claim.Different` are the two statements Matchmark proves. Both sides start with the same registers and the
same memory. In the end every byte of memory is compared, except those that only `scratch` parts have.
-/

set_option autoImplicit false

namespace Matchmark

open RV32

/-- What the code may do with a part of memory. -/
inductive Access
  /-- read it -/
  | read
  /-- read it and write to it -/
  | write
  /-- the same, but what the part holds in the end is not compared -/
  | scratch
  deriving DecidableEq, Repr

/-- A part of memory that the code may use. -/
structure Part where
  /-- the part begins at the address in this register when the code is entered, -/
  reg : Reg
  /-- plus this number -/
  offset : Word
  /-- how many bytes it has -/
  size : Nat
  access : Access
  deriving DecidableEq, Repr

/-- The addresses of the part for the registers when the code is entered. -/
def Part.region (p : Part) (r : Regs) : Region :=
  ⟨read r p.reg + p.offset, p.size, p.access != .read⟩

/-- One condition on a register when the code is entered. -/
inductive Cond
  /-- the register holds exactly this value -/
  | eq (reg : Reg) (value : Word)
  /-- the register is below this value, both read as unsigned numbers -/
  | below (reg : Reg) (value : Word)
  /-- the register is a multiple of this number, read as an unsigned number -/
  | multipleOf (reg : Reg) (n : Nat)
  /-- the register, read as a signed number, fits in this many bits -/
  | signed (reg : Reg) (bits : Nat)
  /-- the two parts share no byte -/
  | apart (a b : Part)
  deriving DecidableEq, Repr

/-- Whether the condition holds for these registers. -/
def Cond.Holds (r : Regs) : Cond → Prop
  | .eq reg value => read r reg = value
  | .below reg value => (read r reg).toNat < value.toNat
  | .multipleOf reg n => (read r reg).toNat % n = 0
  | .signed reg bits => -(2 ^ (bits - 1) : Int) ≤ (read r reg).toInt ∧ (read r reg).toInt < 2 ^ (bits - 1)
  | .apart a b => ∀ address, ¬ ((a.region r).Has address 1 ∧ (b.region r).Has address 1)

/-- Bytes of memory that hold given numbers when the code is entered. -/
structure Known where
  /-- the first byte is at the address in this register when the code is entered, -/
  reg : Reg
  /-- plus this number -/
  offset : Word
  /-- the numbers, one for each byte, from the first byte on -/
  bytes : List (BitVec 8)
  deriving DecidableEq, Repr

/-- Whether the bytes hold their numbers in this state. Byte `i` is at the first address plus `i`. -/
def Known.Holds (k : Known) (s : State) : Prop :=
  ∀ x ∈ k.bytes.zipIdx, s.mem (read s.regs k.reg + k.offset + BitVec.ofNat 32 x.2) = x.1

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
  /-- the parts of memory that the code may use. Parts may overlap. -/
  memory : List Part := []
  /-- bytes of memory whose numbers are given when the code is entered -/
  known : List Known := []
  deriving DecidableEq, Repr

/-- All parts of memory that the code may use, for the registers when the code is entered. -/
def Claim.parts (c : Claim) (r : Regs) : List Region :=
  c.memory.map (·.region r)

/-- Whether this input counts: the registers meet all conditions, and the known bytes hold their numbers. -/
def Claim.Allows (c : Claim) (s : State) : Prop :=
  (∀ cond ∈ c.assume, cond.Holds s.regs) ∧ ∀ k ∈ c.known, k.Holds s

/-- Whether a byte may be different in the end: some part has it, and all that have it are `scratch`. -/
def Claim.mayDifferAt (c : Claim) (r : Regs) (address : Word) : Prop :=
  (∃ p ∈ c.memory, (p.region r).Has address 1) ∧
  ∀ p ∈ c.memory, (p.region r).Has address 1 → p.access = .scratch

/-- Both returned to the same place, with the same values in the registers and bytes that are compared. -/
def Claim.Agree (c : Claim) (r : Regs) (a b : Exit) : Prop :=
  a.target = b.target ∧ (∀ i : Reg, i ∉ c.mayDiffer → read a.regs i = read b.regs i) ∧
    ∀ address, ¬ c.mayDifferAt r address → a.mem address = b.mem address

/--
The code behaves the same: for every input that counts, both pieces return and agree. At least one
input must count, so impossible conditions prove nothing.
-/
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ s, c.Allows s
  sameResult : ∀ s, c.Allows s →
    ∃ a b, Returns c.left (c.parts s.regs) a 0 s ∧ Returns c.right (c.parts s.regs) b 0 s ∧
      c.Agree s.regs a b

/--
There is an input that counts, on which both pieces return and disagree. Both return to a multiple of
four, so that processors without compressed instructions can do this too.
-/
def Claim.Different (c : Claim) : Prop :=
  ∃ s a b, c.Allows s ∧ Returns c.left (c.parts s.regs) a 0 s ∧ Returns c.right (c.parts s.regs) b 0 s ∧
    a.Aligned ∧ b.Aligned ∧ ¬ c.Agree s.regs a b

/-- No claim can get both verdicts. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨r, a, b, hr, ha, hb, _, _, hn⟩
  obtain ⟨a', b', ha', hb', hab⟩ := h.sameResult r hr
  cases ha.unique ha'
  cases hb.unique hb'
  exact hn hab

end Matchmark
