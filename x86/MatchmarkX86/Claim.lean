/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import X86

/-! What it means that two pieces of x86-64 code do the same. Only code without memory, jumps and
calls: anything else makes both `Equivalent` and `Different` false. No verdict rests on this file. -/
namespace MatchmarkX86
open X86

/-- `p` ends in a state with `P`, whatever the processor does where the model leaves a result open.
False if `p` faults, leaves the model, or uses memory or anything else outside the registers. -/
def Always {α : Type} (P : α → Prop) : Prog α → Prop
  | .ret a => P a
  | .ask (.any _) k => ∀ n : Nat, Always P (k n)
  | .ask (.choice _) k => ∀ b : Bool, Always P (k b)
  | _ => False

/-- The bytes of each instruction. -/
abbrev Code := List (List Byte)

/-- The instruction that exactly these bytes encode on every processor in 64-bit mode. -/
def decode (bytes : List Byte) : Option Instr := decodeBytes (Encode.baseline .long64 []) bytes

/-- Carry out one instruction after the other. Traps, breakpoints and the check of branch targets
are left out. -/
def run (cpu : CpuModel) : Code → Regs → Prog Regs
  | [], r => .ret r
  | bytes :: rest, r =>
    match decode bytes with
    | none => .exit (.stuck .instruction)
    | some i =>
      (i.dispatch ⟨cpu, r⟩ { r with rip := r.rip + Bits.ofNat 64 bytes.length }).bind fun x =>
        run cpu rest x.2

structure Claim where
  left : Code
  right : Code
  /-- General registers that may differ at the end. All others have to agree. -/
  mayDiffer : List Gpr := []
  /-- Flags that have to agree at the end. -/
  flags : List Flag := []

/-- All registers agree, but for RIP and what the claim lets differ. -/
def Claim.Agree (c : Claim) (a b : Regs) : Prop :=
  (∀ g, g ∉ c.mayDiffer → a.gpr.get g = b.gpr.get g) ∧
    (∀ f ∈ c.flags, a.flags.get f = b.flags.get f) ∧
    a.flags.df = b.flags.df ∧
    { a with rip := b.rip, gpr := b.gpr, flags := b.flags } = b

/-- On every processor and from all registers in 64-bit mode, both sides end and agree. -/
def Claim.Equivalent (c : Claim) : Prop :=
  ∀ cpu r, r.in64BitMode = true →
    Always (fun a => Always (c.Agree a) (run cpu c.right r)) (run cpu c.left r)

/-- From some registers both sides end and never agree. -/
def Claim.Different (c : Claim) : Prop :=
  ∃ cpu r, r.in64BitMode = true ∧
    Always (fun a => Always (fun b => ¬ c.Agree a b) (run cpu c.right r)) (run cpu c.left r)

theorem Always.not_false {α : Type} {p : Prog α} : ¬ Always (fun _ => False) p := by
  intro h
  induction p with
  | ret => exact h
  | exit => exact h
  | ask q k ih =>
    cases q with
    | any => exact ih (0 : Nat) (h 0)
    | choice => exact ih Bool.false (h Bool.false)
    | _ => exact h

theorem Always.and {α : Type} {P Q : α → Prop} {p : Prog α} (hp : Always P p) (hq : Always Q p) :
    Always (fun a => P a ∧ Q a) p := by
  induction p with
  | ret => exact ⟨hp, hq⟩
  | exit => exact hp
  | ask q k ih =>
    cases q with
    | any => exact fun n => ih n (hp n) (hq n)
    | choice => exact fun b => ih b (hp b) (hq b)
    | _ => exact hp

theorem Always.mono {α : Type} {P Q : α → Prop} {p : Prog α} (h : ∀ a, P a → Q a)
    (hp : Always P p) : Always Q p := by
  induction p with
  | ret => exact h _ hp
  | exit => exact hp
  | ask q k ih =>
    cases q with
    | any => exact fun n => ih n (hp n)
    | choice => exact fun b => ih b (hp b)
    | _ => exact hp

/-- No claim is both. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨cpu, r, hr, hd⟩
  exact Always.not_false (((h cpu r hr).and hd).mono fun _ x =>
    Always.not_false ((x.1.and x.2).mono fun _ y => y.2 y.1))

end MatchmarkX86
