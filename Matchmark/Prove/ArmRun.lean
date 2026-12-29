/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Joined
import Matchmark.Prove.Sat.Index
import Matchmark.Trusted.ArmClaim

/-! Running Arm code and proving a difference for one input. -/
set_option autoImplicit false
namespace Matchmark.Prove
open Armv6M
open Sat (ready)

/-- The flags as the lowest four bits of a word. -/
private def flagWord (f : Flags) : Word :=
  .ofNat 32 (f.n.toNat + 2 * f.z.toNat + 4 * f.c.toNat + 8 * f.v.toNat)

/-- Where the 32 bits of a register begin in the number that holds a state. The 64 bits below them are free. -/
private def place (i : Reg) : Nat := 64 + 32 * i.val

/-- Where the flags begin, above all registers. -/
private def flagsPlace : Nat := 64 + 32 * 15

/-- A state as one number. -/
private def inOne (s : State) : Nat :=
  2 ^ 64 * joined (fun i => if h : i < 15 then s.regs ⟨i, h⟩ else flagWord s.flags) 16 0

/-- The state that is in such a number. Its parts take the kernel the same time however many steps were before. -/
private def fromOne (all : Nat) : State where
  regs i := .ofNat 32 (all >>> place i)
  flags :=
    let w : Word := .ofNat 32 (all >>> flagsPlace)
    ⟨w.getLsbD 0, w.getLsbD 1, w.getLsbD 2, w.getLsbD 3⟩

/-- The register that an instruction writes, if it writes one. -/
def armWritten : Instr → Option Reg
  | .adds d .. | .subs d .. | .movs d _ | .ands d _ | .eors d _ | .orrs d _ | .bics d _ | .mvns d _ | .lsls d _
  | .lsrs d _ | .asrs d _ | .rors d _ | .adcs d _ | .sbcs d _ | .bytes _ d _ | .addsConst d .. | .subsConst d ..
  | .rsbs d _ | .lslsConst d .. | .lsrsConst d .. | .asrsConst d .. | .ldrPc d _ => some (low d)
  | .mov d _ | .add d _ => some d
  | .cmpConst .. | .cmp .. | .cmn .. | .tst .. | .nop | .branch .. | .jump .. | .bx .. => none

/-- The number for the state `s`, which this instruction made of the state in `all`. -/
private def after (i : Instr) (s : State) (all : Nat) : Nat :=
  let all := match armWritten i with
    | some d => replace all (place d) 32 (s.regs d).toNat
    | none => all
  replace all flagsPlace 32 (flagWord s.flags).toNat

private def runFrom (code : List (BitVec 16)) (aligned : Bool) : Nat → Nat → Nat → Option Exit
  | 0, _, _ => none
  | n + 1, index, all =>
    match step code aligned index (fromOne all), code[index]?.bind decode with
    | some (.exit e), _ => some e
    | some (.at next s), some i => ready next fun next => ready (after i s all) fun all =>
        ready (counted all n) fun all => runFrom code aligned n next all
    | _, _ => none

/--
Runs code from halfword `index` for so many steps at most. `none` says that it did not return within them or that
the model does not cover a step.
-/
def armRun (code : List (BitVec 16)) (aligned : Bool) (n index : Nat) (s : State) : Option Exit :=
  ready (inOne s) fun all => runFrom code aligned n index all

private theorem flags_of_word {f : Flags} {w : Word} (h : w = flagWord f) :
    (⟨w.getLsbD 0, w.getLsbD 1, w.getLsbD 2, w.getLsbD 3⟩ : Flags) = f := by
  subst h
  obtain ⟨n, z, c, v⟩ := f
  cases n <;> cases z <;> cases c <;> cases v <;> rfl

private theorem fromOne_inOne (s : State) : fromOne (inOne s) = s := by
  have part (i : Nat) (hi : i < 16) : BitVec.ofNat 32 (inOne s >>> (64 + 32 * i)) =
      if h : i < 15 then s.regs ⟨i, h⟩ else flagWord s.flags := by
    rw [Nat.shiftRight_add, inOne, Nat.shiftRight_eq_div_pow _ 64, Nat.mul_div_cancel_left _ (by decide),
      joined_at _ 0 hi]
    simp only [Nat.zero_add]
  refine congr (congrArg State.mk (funext fun i => ?_)) (flags_of_word ?_)
  · exact (part i.val (Nat.lt_succ_of_lt i.isLt)).trans (dite_eq_left i.isLt)
  · exact (part 15 (by decide)).trans (dite_eq_right (by decide))

private theorem fromOne_counted (all n : Nat) : fromOne (counted all n) = fromOne all := by
  have same (i : Nat) (h : 64 ≤ i) : BitVec.ofNat 32 (counted all n >>> i) = .ofNat 32 (all >>> i) :=
    replace_outside (place := 0) (width := 64) all n (.inr h)
  unfold fromOne
  rw [same flagsPlace (by decide)]
  exact congrArg (State.mk · _) (funext fun i => same (place i) (Nat.le_add_right 64 _))

private theorem fromOne_flags (all : Nat) (f : Flags) :
    fromOne (replace all flagsPlace 32 (flagWord f).toNat) = ⟨(fromOne all).regs, f⟩ := by
  refine congr (congrArg State.mk (funext fun i => ?_)) (flags_of_word ?_)
  · exact replace_outside all _ (.inl (by have := i.isLt; unfold place flagsPlace; omega))
  · refine (replace_inside all (flagWord f).toNat (i := 0) (Nat.le_refl 32)).trans ?_
    rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem fromOne_write (all : Nat) (d : Reg) (v : Word) :
    (fromOne (replace all (place d) 32 v.toNat)).regs = write (fromOne all).regs d v := by
  funext i
  unfold write
  by_cases e : i = d
  · subst e
    rw [ite_eq_left rfl]
    refine (replace_inside all v.toNat (i := 0) (Nat.le_refl 32)).trans ?_
    rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [ite_eq_right e]
    refine replace_outside all v.toNat ?_
    have : i.val ≠ d.val := fun same => e (Fin.ext same)
    unfold place
    omega

private theorem write_same (r : Regs) (d : Reg) (v : Word) : write r d v = write r d (write r d v d) := by
  simp only [write, ↓reduceIte]

/-- A step changes at most the register that `armWritten` names. -/
private theorem regs_of_step {code : List (BitVec 16)} {aligned : Bool} {index next : Nat} {before s : State}
    {i : Instr} (h : step code aligned index before = some (.at next s)) (hi : code[index]?.bind decode = some i) :
    s.regs = match armWritten i with
      | some d => write before.regs d (s.regs d)
      | none => before.regs := by
  unfold step at h
  simp only [hi] at h
  cases i with
  | bx m => simp only at h; split at h <;> cases h
  | branch c offset =>
    simp only at h
    split at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; rfl
    · cases h; rfl
  | jump offset =>
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h; rfl
  | ldrPc t offset =>
    simp only at h
    split at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact write_same ..
    · cases h
  | _ => cases h; first | rfl | exact write_same ..

private theorem fromOne_after {code : List (BitVec 16)} {aligned : Bool} {index next all : Nat} {s : State}
    {i : Instr} (h : step code aligned index (fromOne all) = some (.at next s))
    (hi : code[index]?.bind decode = some i) : fromOne (after i s all) = s := by
  have regs := regs_of_step h hi
  unfold after
  rw [fromOne_flags]
  refine congrArg (State.mk · s.flags) ?_
  cases hw : armWritten i with
  | some d =>
    rw [hw] at regs
    exact (fromOne_write ..).trans regs.symm
  | none =>
    rw [hw] at regs
    exact regs.symm

private theorem returns_of_runFrom {code : List (BitVec 16)} {aligned : Bool} {e : Exit} {n index all : Nat}
    (h : runFrom code aligned n index all = some e) : Returns code aligned e index (fromOne all) := by
  induction n generalizing index all with
  | zero => cases h
  | succ n ih =>
    unfold runFrom at h
    split at h
    · rename_i hs
      cases h
      exact .ret hs
    · rename_i hs hi
      rw [Sat.ready_eq, Sat.ready_eq, Sat.ready_eq] at h
      have rest := ih h
      rw [fromOne_counted, fromOne_after hs hi] at rest
      exact .step hs rest
    · cases h

theorem returns_of_armRun {code : List (BitVec 16)} {aligned : Bool} {e : Exit} {n index : Nat} {s : State}
    (h : armRun code aligned n index s = some e) : Returns code aligned e index s :=
  fromOne_inOne s ▸ returns_of_runFrom ((Sat.ready_eq ..).symm.trans h)

instance armAllowsDecidable (c : Claim) (s : State) : Decidable (c.Allows s) := by
  unfold Claim.Allows
  infer_instance

instance armAgreeDecidable (c : Claim) (a b : Exit) : Decidable (c.Agree a b) := by
  unfold Claim.Agree
  infer_instance

def armShows (c : Claim) (s : State) (n : Nat) : Bool :=
  match armRun c.left c.align n 0 s, armRun c.right c.align n 0 s with
  | some a, some b => c.Allows s ∧ ¬ c.Agree a b
  | _, _ => false

theorem armDifferent_of_shows {c : Claim} {s : State} {n : Nat}
    (h : armShows c s n = true) : c.Different := by
  unfold armShows at h
  split at h
  · rename_i ha hb
    have ⟨allowed, different⟩ := of_decide_eq_true h
    exact ⟨s, _, _, allowed, returns_of_armRun ha, returns_of_armRun hb, different⟩
  · cases h
end Matchmark.Prove
