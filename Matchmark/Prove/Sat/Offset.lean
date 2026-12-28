/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Index
import Matchmark.Trusted.RV32

/-!
# Sums with a constant

A compiler moves the stack pointer down and up again, and a pointer from one element to the next. For each such
sum an `Offset` says which row it starts from and what it has more. Constants are added up at once, so the row
that a sum starts from is never such a sum itself.

This answers two questions without clauses. `(sp - 32) + 32` is in the row of `sp`, because it starts there and
has nothing more. And two numbers that start from the same row have a known difference, so they are equal
exactly if that difference is zero.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- Row `row` holds what row `base` holds, plus the number `plus`. -/
structure Offset where
  row : Nat
  base : Nat
  plus : Word

namespace Offset

def Holds (o : Offset) (rows : Nat → Word) : Prop := rows o.row = rows o.base + o.plus

/-- The row that row `x` starts from, and what it has more. A row that is no such sum starts from itself. -/
def origin (sums : Index Offset) (x : Nat) : Nat × Word :=
  match (sums.get x).find? fun o => o.row == x with
  | some ⟨_, base, plus⟩ => (base, plus)
  | none => (x, 0#32)

/-- The row that row `x` starts from, and what it has more after a change. The number is worked out at once. -/
def changed (sums : Index Offset) (x : Nat) (change : Word → Word) : Option (Nat × Word) :=
  match origin sums x with
  | (base, plus) => ready (change plus).toNat fun n => some (base, .ofNat 32 n)

/--
The row that a result starts from, and what it has more, if it is a sum with a constant. The operation is
done on the numbers in rows `x` and `y`. `a` and `b` are these numbers, where they are known.
-/
def result (sums : Index Offset) (op : Op) (x y : Nat) (a b : Option Word) : Option (Nat × Word) :=
  match op, a, b with
  | .add, none, some b => changed sums x (· + b)
  | .add, some a, none => changed sums y (· + a)
  | .sub, none, some b => changed sums x (· - b)
  | _, _, _ => none

/-- The row that holds what row `base` holds plus this number, if there is one. -/
def find (sums : Index Offset) (base : Nat) (plus : Word) : Option Nat :=
  if plus = 0#32 then some base
  else ((sums.get (base + plus.toNat)).find? fun o => o.base == base && decide (o.plus = plus)).map (·.row)

/-- What row `x` has more than row `y`, if both start from the same row. -/
def difference (sums : Index Offset) (x y : Nat) : Option Word :=
  match origin sums x, origin sums y with
  | (base, plus), (base', plus') => if base = base' then some (plus - plus') else none

/-- Whether a branch is taken, if the difference of its two numbers says so. -/
def decides (difference : Word) : Branch → Option Bool
  | .eq => some (difference == 0#32)
  | .ne => some (difference != 0#32)
  -- which number is smaller depends on where they start
  | .lt | .ge | .ltu | .geu => none

/--
`go` with all sums, where the number in row `z` is one more if it starts from a row and has something more. A
sum is found by its row, and by the row that it starts from together with its constant.
-/
def learn {α : Type} (sums : Index Offset) (z : Nat) (sum : Option (Nat × Word)) (go : Index Offset → α) : α :=
  -- a table that stays as it is has to be handed on as the same term, not as one more thing to work out
  match sum with
  | some (base, plus) => go ((sums.add ⟨z, base, plus⟩ z).add ⟨z, base, plus⟩ (base + plus.toNat))
  | none => go sums

variable {sums : Index Offset} {rows : Nat → Word}

theorem origin_holds (h : ∀ o ∈ sums, o.Holds rows) {x base : Nat} {plus : Word}
    (hx : origin sums x = (base, plus)) : rows x = rows base + plus := by
  unfold origin at hx
  split at hx
  · rename_i row _ _ hf
    cases hx
    have same : row = x := by simpa using List.find?_some hf
    exact same ▸ h _ (Index.mem_of_mem_get (List.mem_of_find?_eq_some hf))
  · cases hx
    simp

theorem changed_holds (h : ∀ o ∈ sums, o.Holds rows) {x base : Nat} {change : Word → Word} {plus : Word}
    (hx : changed sums x change = some (base, plus)) :
    ∃ first, rows x = rows base + first ∧ change first = plus := by
  unfold changed at hx
  split at hx
  rename_i first ho
  simp only [ready_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact ⟨first, origin_holds h ho, rfl⟩

theorem result_holds (h : ∀ o ∈ sums, o.Holds rows) {op : Op} {x y : Nat} {a b : Option Word} {base : Nat}
    {plus : Word} (hr : result sums op x y a b = some (base, plus)) (ha : ∀ v, a = some v → rows x = v)
    (hb : ∀ v, b = some v → rows y = v) : op.eval (rows x) (rows y) = rows base + plus := by
  unfold result at hr
  split at hr
  · obtain ⟨first, hx, rfl⟩ := changed_holds h hr
    simp only [Op.eval, hx, hb _ rfl]
    bv_omega
  · obtain ⟨first, hy, rfl⟩ := changed_holds h hr
    simp only [Op.eval, hy, ha _ rfl]
    bv_omega
  · obtain ⟨first, hx, rfl⟩ := changed_holds h hr
    simp only [Op.eval, hx, hb _ rfl]
    bv_omega
  · cases hr

theorem find_holds (h : ∀ o ∈ sums, o.Holds rows) {base z : Nat} {plus : Word}
    (hz : find sums base plus = some z) : rows z = rows base + plus := by
  unfold find at hz
  split at hz
  · rename_i zero
    cases hz
    simp [zero]
  · simp only [Option.map_eq_some_iff] at hz
    obtain ⟨o, ho, rfl⟩ := hz
    have same := List.find?_some ho
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact h o (Index.mem_of_mem_get (List.mem_of_find?_eq_some ho))

theorem difference_holds (h : ∀ o ∈ sums, o.Holds rows) {x y : Nat} {d : Word}
    (hd : difference sums x y = some d) : rows x - rows y = d := by
  unfold difference at hd
  split at hd
  rename_i hx hy
  split at hd
  · rename_i same
    cases hd
    rw [origin_holds h hx, origin_holds h hy, same]
    bv_omega
  · cases hd

theorem decides_holds {v w : Word} {c : Branch} {taken : Bool} (h : decides (v - w) c = some taken) :
    taken = c.eval v w := by
  have same : (v - w == 0#32) = (v == w) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor <;> intro _ <;> bv_omega
  cases c <;> cases h
  · exact same
  · exact congrArg (!·) same

/-- What is known of the sums stays true with one more. -/
theorem learn_holds {α : Type} (h : ∀ o ∈ sums, o.Holds rows) {z : Nat} {sum : Option (Nat × Word)}
    (new : ∀ base plus, sum = some (base, plus) → rows z = rows base + plus) :
    ∃ sums', (∀ o ∈ sums', o.Holds rows) ∧ ∀ go : Index Offset → α, learn sums z sum go = go sums' := by
  unfold learn
  split
  · rename_i base plus
    refine ⟨_, fun o ho => ?_, fun _ => rfl⟩
    rcases Index.mem_add ho with rfl | ho
    · exact new base plus rfl
    · rcases Index.mem_add ho with rfl | ho
      · exact new base plus rfl
      · exact h o ho
  · exact ⟨sums, h, fun _ => rfl⟩

end Offset

end Matchmark.Prove.Sat
