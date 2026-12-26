/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Choice
import Matchmark.Prove.Sat.Check

/-! # Clauses for open places in code with branches -/

set_option autoImplicit false

namespace Matchmark.Prove.Sat
open RV32

structure Place where
  /-- The next instruction. -/
  index : Nat
  /-- A bit that is one if the run got here. -/
  guard : Lit
  /-- The row holding a register, if the run got here. -/
  row : Nat → Nat

/-- If the guard is one, the rows hold registers for which `Here` is true. -/
def Place.Fits (p : Place) (rows : Nat → Word) (Here : Nat → Regs → Prop) : Prop :=
  p.guard.eval rows = true → ∃ r, Here p.index r ∧ ∀ i : Reg, rows (p.row i.toNat) = read r i

/-- Row `z` holds the differing bits; bit 0 of row `z + 1` says there are none. -/
def equalFamilies (x y z : Nat) : List Family :=
  xorFamilies x y z ++
    [{ count := 1, fixed := ⟨z + 1, 0, true⟩ :: (List.range 32).map fun bit => ⟨z, bit, true⟩ },
     { count := 32, fixed := [⟨z + 1, 0, false⟩], moving := [⟨z, 0, false⟩] }]

theorem equalFamilies_hold {rows : Nat → Word} {x y z : Nat}
    (h0 : rows z = rows x ^^^ rows y) (h1 : rows (z + 1) = if rows x = rows y then 1#32 else 0#32) :
    (∀ f ∈ equalFamilies x y z, f.Holds rows) ∧
      Lit.eval rows ⟨z + 1, 0, true⟩ = decide (rows x = rows y) := by
  by_cases he : rows x = rows y
  · have hz : rows z = 0#32 := by simp [h0, he]
    have ho : rows (z + 1) = 1#32 := by simpa [he] using h1
    constructor
    · intro f hf
      simp only [equalFamilies, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl | rfl
      · exact xorFamilies_hold h0 f hf
      · intro i hi
        left
        refine ⟨⟨z + 1, 0, true⟩, ?_, ?_⟩ <;> simp [Lit.Holds, ho]
      · intro i hi
        right
        refine ⟨⟨z, 0, false⟩, by simp, ?_⟩
        simp [Lit.Holds, hz, hi]
    · simp [Lit.eval, ho, he]
  · have ho : rows (z + 1) = 0#32 := by simpa [he] using h1
    have hz : rows z ≠ 0#32 := by
      intro h
      apply he
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hv := congrArg (fun v : Word => v.getLsbD i) h
      simp [h0] at hv
      cases hx : (rows x).getLsbD i <;> cases hy : (rows y).getLsbD i <;> simp_all
    have hb : ∃ i, i < 32 ∧ (rows z).getLsbD i = true := by
      by_cases hn : ∃ i, i < 32 ∧ (rows z).getLsbD i = true
      · exact hn
      exfalso
      apply hz
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hfalse : (rows z).getLsbD i = false := by
        cases h : (rows z).getLsbD i <;> simp_all
      simp [hfalse]
    constructor
    · intro f hf
      simp only [equalFamilies, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl | rfl
      · exact xorFamilies_hold h0 f hf
      · intro i hi
        obtain ⟨b, hb, hv⟩ := hb
        left
        refine ⟨⟨z, b, true⟩, ?_, ?_⟩
        · simp [hb]
        · simp [Lit.Holds, hb, hv]
      · intro i hi
        left
        refine ⟨⟨z + 1, 0, false⟩, by simp, ?_⟩
        simp [Lit.Holds, ho]
    · simp [Lit.eval, ho, he]

/-- A branch makes two places out of one. `c` says whether it is taken. -/
def Place.split (p : Place) (c : Lit) (taken next z : Nat) : Place × Place × List Family :=
  ({ p with index := taken, guard := ⟨z, 0, true⟩ },
   { p with index := next, guard := ⟨z + 1, 0, true⟩ },
   bitBothFamilies true p.guard c ⟨z, 0, true⟩ ++
     bitBothFamilies true p.guard c.flip ⟨z + 1, 0, true⟩)

/-- Splitting preserves the run and gives exactly the guards selected by the condition. -/
theorem Place.split_holds {p : Place} {c : Lit} {taken next z : Nat}
    {rows : Nat → Word} {Here : Nat → Regs → Prop}
    (hp : p.guard.bit < 32) (hc : c.bit < 32)
    (ht : rows z = if p.guard.eval rows && c.eval rows then 1#32 else 0#32)
    (hn : rows (z + 1) = if p.guard.eval rows && !c.eval rows then 1#32 else 0#32)
    (step : ∀ r, Here p.index r →
      Here (if c.eval rows then taken else next) r) :
    (∀ f ∈ (p.split c taken next z).2.2, f.Holds rows) ∧
    (p.split c taken next z).1.guard.eval rows = (p.guard.eval rows && c.eval rows) ∧
    (p.split c taken next z).2.1.guard.eval rows = (p.guard.eval rows && !c.eval rows) ∧
    (p.Fits rows Here → (p.split c taken next z).1.Fits rows Here ∧
      (p.split c taken next z).2.1.Fits rows Here) := by
  have flip : c.flip.eval rows = !c.eval rows := by
    simp [Lit.eval, Lit.flip]
    cases (rows c.row).getLsbD c.bit <;> cases c.value <;> rfl
  have et : Lit.eval rows ⟨z, 0, true⟩ = (p.guard.eval rows && c.eval rows) := by
    change ((rows z).getLsbD 0 == true) = _
    rw [ht]
    cases p.guard.eval rows <;> cases c.eval rows <;> rfl
  have en : Lit.eval rows ⟨z + 1, 0, true⟩ = (p.guard.eval rows && !c.eval rows) := by
    change ((rows (z + 1)).getLsbD 0 == true) = _
    rw [hn]
    cases p.guard.eval rows <;> cases c.eval rows <;> rfl
  refine ⟨?_, et, en, ?_⟩
  · intro f hf
    simp only [Place.split, List.mem_append] at hf
    rcases hf with hf | hf
    · exact bitBothFamilies_hold hp hc (by simp) et f hf
    · exact bitBothFamilies_hold hp (by simpa [Lit.flip] using hc) (by simp)
        (by simpa [flip] using en) f hf
  · intro fits
    constructor
    · intro h
      change Lit.eval rows ⟨z, 0, true⟩ = true at h
      rw [et] at h
      have hg : p.guard.eval rows = true := (Bool.and_eq_true_iff.mp h).1
      have hc' : c.eval rows = true := (Bool.and_eq_true_iff.mp h).2
      obtain ⟨r, hr, rr⟩ := fits hg
      exact ⟨r, by simpa [hc', Place.split] using step r hr, rr⟩
    · intro h
      change Lit.eval rows ⟨z + 1, 0, true⟩ = true at h
      rw [en] at h
      have hg : p.guard.eval rows = true := (Bool.and_eq_true_iff.mp h).1
      have hc' : c.eval rows = false := by simpa using (Bool.and_eq_true_iff.mp h).2
      obtain ⟨r, hr, rr⟩ := fits hg
      exact ⟨r, by simpa [hc', Place.split] using step r hr, rr⟩

/-- Exactly one split guard is true when the original guard is true. -/
theorem Place.split_one {p : Place} {c : Lit} {taken next z : Nat} {rows : Nat → Word}
    (ht : rows z = if p.guard.eval rows && c.eval rows then 1#32 else 0#32)
    (hn : rows (z + 1) = if p.guard.eval rows && !c.eval rows then 1#32 else 0#32) :
    ((p.split c taken next z).1.guard.eval rows ^^ (p.split c taken next z).2.1.guard.eval rows) =
      p.guard.eval rows := by
  change (((rows z).getLsbD 0 == true) ^^ ((rows (z + 1)).getLsbD 0 == true)) = _
  rw [ht, hn]
  cases p.guard.eval rows <;> cases c.eval rows <;> rfl

/-- The registers that are in different rows. -/
def Place.apart (p q : Place) : List Nat :=
  (List.range 32).filter fun i => p.row i != q.row i

/-- Two places with the same next instruction become one. New rows start at `z`. -/
def Place.join (p q : Place) (z : Nat) : Place × List Family :=
  let regs := p.apart q
  ({ index := p.index
     guard := ⟨z, 0, true⟩
     row := fun i => if regs.contains i then z + 1 + regs.idxOf i else p.row i },
   bitBothFamilies false p.guard q.guard ⟨z, 0, true⟩ ++
     regs.zipIdx.flatMap fun (i, k) => choiceFamilies p.guard (p.row i) (q.row i) (z + 1 + k))

/-- What `join` puts in the new rows. -/
def Place.joinRows (p q : Place) (rows : Nat → Word) : List Word :=
  (if p.guard.eval rows || q.guard.eval rows then 1#32 else 0#32) ::
    (p.apart q).map fun i => if p.guard.eval rows then rows (p.row i) else rows (q.row i)

theorem Place.mem_apart {p q : Place} {i : Nat} :
    i ∈ p.apart q ↔ i < 32 ∧ p.row i ≠ q.row i := by
  simp [Place.apart]

/-- A new register row holds the selected old row, including shared rows. -/
theorem Place.join_row {p q : Place} {z : Nat} {rows : Nat → Word} {i : Nat}
    (hi : i < 32)
    (new : ∀ j < (p.joinRows q rows).length, rows (z + j) = (p.joinRows q rows).getD j 0#32) :
    rows ((p.join q z).1.row i) =
      if p.guard.eval rows then rows (p.row i) else rows (q.row i) := by
  by_cases hm : i ∈ p.apart q
  · have hk : (p.apart q).idxOf i < (p.apart q).length := List.idxOf_lt_length_iff.mpr hm
    have hv := new ((p.apart q).idxOf i + 1) (by simp [Place.joinRows]; omega)
    have hi' := List.getElem_idxOf hk
    simp [Place.join, hm, Place.joinRows, hk, hi', Nat.add_assoc] at hv ⊢
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hv
  · have he : p.row i = q.row i := by
      have := (Place.mem_apart (p := p) (q := q) (i := i))
      simp [hi] at this
      exact Classical.not_not.mp (fun h => hm (this.mpr h))
    simp [Place.join, hm, he]

theorem Place.join_holds {p q : Place} {z : Nat} {rows : Nat → Word} {Here : Nat → Regs → Prop}
    (hp : p.guard.bit < 32) (hq : q.guard.bit < 32) (same : p.index = q.index)
    (new : ∀ j < (p.joinRows q rows).length, rows (z + j) = (p.joinRows q rows).getD j 0#32) :
    (∀ f ∈ (p.join q z).2, f.Holds rows) ∧
      (p.join q z).1.guard.eval rows = (p.guard.eval rows || q.guard.eval rows) ∧
      (p.Fits rows Here → q.Fits rows Here → (p.join q z).1.Fits rows Here) := by
  have hz : rows z = if p.guard.eval rows || q.guard.eval rows then 1#32 else 0#32 := by
    have h := new 0 (by simp [Place.joinRows])
    simpa [Place.joinRows] using h
  have hg : Lit.eval rows ⟨z, 0, true⟩ = (p.guard.eval rows || q.guard.eval rows) := by
    change ((rows z).getLsbD 0 == true) = _
    rw [hz]
    cases p.guard.eval rows <;> cases q.guard.eval rows <;> rfl
  refine ⟨?_, hg, ?_⟩
  · intro f hf
    simp only [Place.join, List.mem_append, List.mem_flatMap] at hf
    rcases hf with hf | ⟨⟨i, k⟩, hik, hf⟩
    · exact bitBothFamilies_hold hp hq (by simp) hg f hf
    · have hk := List.mem_zipIdx hik
      simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and] at hk
      have hi : i ∈ p.apart q := by
        rw [hk.2]
        exact List.getElem_mem hk.1
      have hrow := Place.join_row (p := p) (q := q) (z := z) (rows := rows)
        ((Place.mem_apart.mp hi).1) new
      have hind : (p.apart q).idxOf i = k := by
        rw [hk.2]
        exact (show (p.apart q).Nodup from (List.nodup_range (n := 32)).filter _).idxOf_getElem k hk.1
      have hchoice : rows (z + 1 + k) = if p.guard.eval rows then rows (p.row i) else rows (q.row i) := by
        simpa [Place.join, hi, hind] using hrow
      exact choiceFamilies_hold hp hchoice f hf
  · intro fp fq h
    change Lit.eval rows ⟨z, 0, true⟩ = true at h
    rw [hg] at h
    by_cases hp' : p.guard.eval rows = true
    · obtain ⟨r, hr, rr⟩ := fp hp'
      refine ⟨r, hr, ?_⟩
      intro i
      have hi : i.toNat < 32 := by exact i.isLt
      have hrow := Place.join_row (p := p) (q := q) (z := z) (rows := rows) hi new
      simpa [hp', rr i] using hrow
    · have hq' : q.guard.eval rows = true := by simpa [hp'] using h
      obtain ⟨r, hr, rr⟩ := fq hq'
      refine ⟨r, ?_, ?_⟩
      · simpa [Place.join, same] using hr
      · intro i
        have hi : i.toNat < 32 := by exact i.isLt
        have hrow := Place.join_row (p := p) (q := q) (z := z) (rows := rows) hi new
        simpa [hp', rr i] using hrow

end Matchmark.Prove.Sat
