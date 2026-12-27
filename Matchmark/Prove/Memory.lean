/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# What is stored comes back

Two facts about `readMem` and `writeMem` in the processor model: a number that is stored comes back when it
is read from the same address, and a store leaves all other bytes alone.
-/

set_option autoImplicit false

namespace Matchmark.Prove

open RV32

/-- Two parts have no byte in common if neither one's first byte is in the other one. -/
theorem apart_iff (g h : Region) :
    (∀ address, ¬ (g.Has address 1 ∧ h.Has address 1)) ↔
      g.size = 0 ∨ h.size = 0 ∨
        (g.size ≤ (h.base - g.base).toNat ∧ h.size ≤ (g.base - h.base).toNat) := by
  unfold Region.Has
  constructor
  · intro none
    have first := none h.base
    have second := none g.base
    simp only [BitVec.sub_self] at first second
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at first second
    omega
  · intro cases address both
    obtain ⟨inG, inH⟩ := both
    rcases cases with empty | empty | ⟨left, right⟩
    · omega
    · omega
    · bv_omega

instance (r : Regs) (c : Cond) : Decidable (c.Holds r) := by
  cases c with
  | eq _ _ => unfold Cond.Holds; infer_instance
  | below _ _ => unfold Cond.Holds; infer_instance
  | multipleOf _ _ => unfold Cond.Holds; infer_instance
  | apart a b =>
    unfold Cond.Holds
    exact decidable_of_iff _ (apart_iff (a.region r) (b.region r)).symm

/-- Reading one byte that was stored gets the lowest eight bits. -/
theorem read_write_one (m : Mem) (a v : Word) :
    readMem (writeMem m a v 1) a 1 = v &&& 0xff#32 := by
  simp [readMem, writeMem]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- Reading two bytes that were stored gets the lowest sixteen bits. -/
theorem read_write_two (m : Mem) (a v : Word) :
    readMem (writeMem m a v 2) a 2 = v &&& 0xffff#32 := by
  simp [readMem, writeMem]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- Reading four bytes that were stored gets the whole number. -/
theorem read_write_four (m : Mem) (a v : Word) :
    readMem (writeMem m a v 4) a 4 = v := by
  have h2 : a + 1#32 + 1#32 ≠ a := by bv_omega
  have h3 : a + 1#32 + 1#32 + 1#32 ≠ a := by bv_omega
  have h32 : a + 1#32 + 1#32 + 1#32 ≠ a + 1#32 := by bv_omega
  simp [readMem, writeMem, h2, h3, h32]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- Storing `n` bytes leaves all other bytes alone. -/
theorem write_other (m : Mem) (a v b : Word) (n : Nat)
    (h : ∀ k, k < n → b ≠ a + BitVec.ofNat 32 k) : writeMem m a v n b = m b := by
  induction n generalizing a v with
  | zero => rfl
  | succ n ih =>
    have h0 : b ≠ a := by simpa using h 0 (Nat.zero_lt_succ n)
    simp only [writeMem, ite_eq_right h0]
    apply ih
    intro k hk
    have hk' := h (k + 1) (Nat.succ_lt_succ hk)
    simp only [BitVec.ofNat_add] at hk'
    rw [BitVec.add_comm (BitVec.ofNat 32 k) 1#32, ← BitVec.add_assoc] at hk'
    exact hk'

end Matchmark.Prove
