/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Rows
import Matchmark.Trusted.RV32

/-! # The clauses for sums, and the proof that they are true -/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The carries of an addition: bit `i` is what bit `i` gets from the bits below it. -/
def carries (a b : Word) : Word := a ^^^ b ^^^ (a + b)

theorem carries_eq (a b : Word) {i : Nat} (h : i < 32) :
    (carries a b).getLsbD i = BitVec.carry i a b false := by
  simp only [carries, BitVec.getLsbD_xor, BitVec.getLsbD_add h]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl

theorem carries_zero (a b : Word) : (carries a b).getLsbD 0 = false := by
  rw [carries_eq a b (by decide), BitVec.carry_zero]

theorem carries_succ (a b : Word) {i : Nat} (h : i < 31) :
    (carries a b).getLsbD (1 + i) =
      Bool.atLeastTwo (a.getLsbD i) (b.getLsbD i) ((carries a b).getLsbD i) := by
  rw [Nat.add_comm, carries_eq a b (by omega), carries_eq a b (by omega), BitVec.carry_succ]

/-- `s = a + b`, with the carries in row `c` -/
def adderFamilies (a b c s : Nat) : List Family :=
  ([false, true].flatMap fun p => [false, true].flatMap fun q => [false, true].map fun r =>
    { count := 32, moving := [⟨a, 0, !p⟩, ⟨b, 0, !q⟩, ⟨c, 0, !r⟩, ⟨s, 0, p ^^ q ^^ r⟩] }) ++
  ([false, true].flatMap fun v => [(a, b), (a, c), (b, c)].map fun (x, y) =>
    { count := 31, moving := [⟨x, 0, !v⟩, ⟨y, 0, !v⟩, ⟨c, 1, v⟩] })

/-- No carry comes into the lowest bit. -/
def adderKnown (c : Nat) : List Known := [{ row := c, zeros := 1#32 }]

theorem adderFamilies_hold {rows : Nat → Word} {a b c s : Nat}
    (hs : rows s = rows a + rows b) (hc : rows c = carries (rows a) (rows b)) :
    ∀ f ∈ adderFamilies a b c s, f.Holds rows := by
  intro f hf
  have sum (i : Nat) : (rows s).getLsbD i =
      ((rows a).getLsbD i ^^ (rows b).getLsbD i ^^ (rows c).getLsbD i) := by
    rw [hc, carries, ← hs]
    simp only [BitVec.getLsbD_xor]
    cases (rows a).getLsbD i <;> cases (rows b).getLsbD i <;> cases (rows s).getLsbD i <;> rfl
  rw [adderFamilies, List.mem_append] at hf
  rcases hf with hf | hf <;> simp at hf
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine holds_moving (by simp) fun i _ => ?_
      simp [sum]
      cases (rows a).getLsbD i <;> cases (rows b).getLsbD i <;> cases (rows c).getLsbD i <;> simp
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine holds_moving (by simp) fun i hi => ?_
      have next := carries_succ (rows a) (rows b) hi
      rw [← hc] at next
      simp [next]
      cases (rows a).getLsbD i <;> cases (rows b).getLsbD i <;> cases (rows c).getLsbD i <;> simp

theorem adderKnown_holds {rows : Nat → Word} {a b c : Nat}
    (hc : rows c = carries (rows a) (rows b)) : ∀ k ∈ adderKnown c, k.Holds rows := by
  intro k hk
  simp [adderKnown] at hk
  subst hk
  intro i
  constructor
  · intro hi
    have : i = 0 := by simpa using hi
    subst this
    rw [hc, carries_zero]
  · intro hi
    simp at hi

end Matchmark.Prove.Sat
