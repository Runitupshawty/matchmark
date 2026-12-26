/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-!
# Resolution that Lean's kernel can compute

A SAT solver shows that some conditions contradict each other by resolution: from "p or c" and
"not p or r" follows "c or r", and so on until nothing is left. `Proof.sound` says that such a list
of steps is a proof. Lean's kernel then only has to compute, which it does quickly for natural
numbers.

So everything here is a number. A literal is a number, and literals `k` and `k ^^^ 32` are each
other's opposites. A clause, which says that at least one of its literals is true, is the number
with exactly the bits of its literals set.

The definitions use recursors (`.rec`) and plain functions on `Nat`, and compute a value before
they go on (`force`). Lean's kernel is much slower with anything nicer, or runs out of stack.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

/-- Which literals are true. -/
structure Truth where
  lit : Nat → Bool
  opposite : ∀ k, lit (k ^^^ 32) = !lit k

/-- One of the clause's literals is true. -/
def Holds (t : Truth) (c : Nat) : Prop := ∃ k, c.testBit k = true ∧ t.lit k = true

theorem not_holds_zero {t : Truth} : ¬ Holds t 0 := by
  rintro ⟨k, h, _⟩
  simp at h

/--
What follows from two clauses by cases on literal `p`. This is true for any `p`, so nobody has to
check that `p` is really in the clauses.
-/
def resolve (c r p : Nat) : Nat :=
  Nat.lor (Nat.xor c (Nat.shiftLeft 1 (Nat.xor p 32))) (Nat.xor r (Nat.shiftLeft 1 p))

theorem holds_resolve {t : Truth} {c r : Nat} (p : Nat) (hc : Holds t c) (hr : Holds t r) :
    Holds t (resolve c r p) := by
  show Holds t ((c ^^^ (1 <<< (p ^^^ 32))) ||| (r ^^^ (1 <<< p)))
  obtain ⟨i, hi, li⟩ := hc
  obtain ⟨j, hj, lj⟩ := hr
  by_cases hp : t.lit p = true
  · have : p ^^^ 32 ≠ i := by
      rintro rfl
      rw [t.opposite, hp] at li
      cases li
    exact ⟨i, by simp [Nat.testBit_or, Nat.testBit_xor, hi, Nat.one_shiftLeft, this], li⟩
  · have : p ≠ j := by
      rintro rfl
      exact hp lj
    exact ⟨j, by simp [Nat.testBit_or, Nat.testBit_xor, hj, Nat.one_shiftLeft, this], lj⟩

/-- The clause without the literals in `known`, which are known to be false. -/
def drop (c known : Nat) : Nat := Nat.xor c (Nat.land c known)

/-- All literals in this number are false. -/
def AllFalse (t : Truth) (known : Nat) : Prop := ∀ k, known.testBit k = true → t.lit k = false

theorem holds_drop {t : Truth} {c known : Nat} (hk : AllFalse t known) (hc : Holds t c) :
    Holds t (drop c known) := by
  show Holds t (c ^^^ (c &&& known))
  obtain ⟨i, hi, li⟩ := hc
  refine ⟨i, ?_, li⟩
  have : known.testBit i = false := by
    cases h : known.testBit i
    · rfl
    · rw [hk i h] at li
      cases li
  simp [Nat.testBit_xor, Nat.testBit_and, hi, this]

/-- A clause with more literals says less. -/
theorem holds_lor {t : Truth} {c : Nat} (more : Nat) (hc : Holds t c) : Holds t (Nat.lor c more) := by
  show Holds t (c ||| more)
  obtain ⟨i, hi, li⟩ := hc
  exact ⟨i, by simp [Nat.testBit_or, hi], li⟩

/-- Goes on with a number after computing it. -/
noncomputable def force {α : Type} (n : Nat) (go : Nat → α) : α :=
  n.rec (go 0) (fun m _ => go (Nat.succ m))

theorem force_eq {α : Type} (n : Nat) (go : Nat → α) : force n go = go n := by
  cases n <;> rfl

/-- Clauses by number. Every number finds some clause. -/
inductive Tree
  | leaf (c : Nat)
  | node (i : Nat) (l r : Tree)

namespace Tree

/-- The clause with number `k`. Numbers below `i` are on the left. -/
noncomputable def get (t : Tree) (k : Nat) : Nat :=
  t.rec (fun c => c) (fun i _ _ l r => (Nat.blt k i).rec r l)

/-- Goes on with a tree after computing its first node. -/
noncomputable def force {α : Type} (t : Tree) (go : Tree → α) : α :=
  t.rec (fun c => go (.leaf c)) (fun i l r _ _ => go (.node i l r))

theorem force_eq {α : Type} (t : Tree) (go : Tree → α) : t.force go = go t := by
  cases t <;> rfl

/-- The tree with another clause under number `k`. -/
noncomputable def set (t : Tree) (k c : Nat) : Tree :=
  t.rec (fun _ => .leaf c) (fun i l r l' r' =>
    (Nat.blt k i).rec (r'.force fun r' => .node i l r') (l'.force fun l' => .node i l' r))

def All (P : Nat → Prop) : Tree → Prop
  | .leaf c => P c
  | .node _ l r => l.All P ∧ r.All P

theorem All.get {P : Nat → Prop} {t : Tree} (h : t.All P) (k : Nat) : P (t.get k) := by
  induction t with
  | leaf c => exact h
  | node i l r hl hr =>
    show P ((Nat.blt k i).rec (r.get k) (l.get k))
    cases Nat.blt k i
    · exact hr h.2
    · exact hl h.1

theorem All.set {P : Nat → Prop} {t : Tree} (h : t.All P) (k : Nat) {c : Nat} (hc : P c) :
    (t.set k c).All P := by
  induction t with
  | leaf _ => exact hc
  | node i l r hl hr =>
    show ((Nat.blt k i).rec ((r.set k c).force fun r' => Tree.node i l r')
      ((l.set k c).force fun l' => Tree.node i l' r) : Tree).All P
    rw [force_eq, force_eq]
    cases Nat.blt k i
    · exact ⟨h.1, hr h.2⟩
    · exact ⟨hl h.1, h.2⟩

end Tree

/--
How a new clause follows from known ones. Some of these come with the problem: `base f i` is the
clause with number `i` in family `f`. The others were derived before.
-/
inductive Chain
  /-- starts with a clause of the problem -/
  | base (f i : Nat)
  /-- starts with a derived clause -/
  | derived (k : Nat)
  /-- resolves what comes from the rest of the chain with a clause of the problem that contains `p` -/
  | withBase (f i p : Nat) (rest : Chain)
  /-- the same with a derived clause -/
  | withDerived (k p : Nat) (rest : Chain)

/-- The clause at the end of the chain. -/
noncomputable def Chain.eval (base : Nat → Nat → Nat) (t : Tree) (c : Chain) : Nat :=
  c.rec base t.get (fun f i p _ v => resolve v (base f i) p) (fun k p _ v => resolve v (t.get k) p)

theorem Chain.holds {truth : Truth} {base : Nat → Nat → Nat} {t : Tree}
    (hb : ∀ f i, Holds truth (base f i)) (ht : t.All (Holds truth)) (c : Chain) :
    Holds truth (c.eval base t) := by
  induction c with
  | base f i => exact hb f i
  | derived k => exact ht.get k
  | withBase f i p _ ih => exact holds_resolve p ih (hb f i)
  | withDerived k p _ ih => exact holds_resolve p ih (ht.get k)

/-- Steps that derive clauses, as a tree so that the kernel does not have to nest its work deeply. -/
inductive Proof
  /-- derives clause number `k` -/
  | one (k : Nat) (c : Chain)
  | seq (p q : Proof)

/-- The derived clauses after these steps. -/
noncomputable def Proof.run (base : Nat → Nat → Nat) (known : Nat) (p : Proof) : Tree → Tree :=
  p.rec (fun k c t => Sat.force (Nat.lor (drop (c.eval base t) known) k) fun v => t.set k v)
    (fun _ _ p q t => (p t).force q)

theorem Proof.run_all {truth : Truth} {base : Nat → Nat → Nat} {known : Nat}
    (hb : ∀ f i, Holds truth (base f i)) (hk : AllFalse truth known) (p : Proof) {t : Tree}
    (ht : t.All (Holds truth)) : (p.run base known t).All (Holds truth) := by
  induction p generalizing t with
  | one k c =>
    show (Sat.force (Nat.lor (drop (c.eval base t) known) k) fun v => t.set k v).All (Holds truth)
    rw [Sat.force_eq]
    exact ht.set k (holds_lor k (holds_drop hk (c.holds hb ht)))
  | seq p q hp hq =>
    show ((p.run base known t).force (q.run base known)).All (Holds truth)
    rw [Tree.force_eq]
    exact hq (hp ht)

/-- A clause that always holds, for places in the tree that are not filled yet. -/
def always : Nat := 0x100000001

theorem holds_always (t : Truth) : Holds t always := by
  cases h : t.lit 0
  · exact ⟨32, by decide, by have := t.opposite 0; simpa [h] using this⟩
  · exact ⟨0, by decide, h⟩

/-- An empty tree with room for `2 ^ depth` clauses, numbered from `start`. -/
def Tree.empty (depth start : Nat) : Tree :=
  match depth with
  | 0 => .leaf always
  | depth + 1 => .node (start + 2 ^ depth) (empty depth start) (empty depth (start + 2 ^ depth))

theorem Tree.empty_all (truth : Truth) (depth start : Nat) :
    (Tree.empty depth start).All (Holds truth) := by
  induction depth generalizing start with
  | zero => exact holds_always truth
  | succ depth ih => exact ⟨ih _, ih _⟩

/--
Whether the steps lead to a clause without literals, as clause number 0. `depth` says how many
clauses there is room for: `2 ^ depth`.
-/
noncomputable def Proof.check (base : Nat → Nat → Nat) (known depth : Nat) (p : Proof) : Bool :=
  Nat.beq ((p.run base known (.empty depth 0)).get 0) 0

/-- Steps that lead to the empty clause show that the clauses of the problem cannot all be true. -/
theorem Proof.sound {truth : Truth} {base : Nat → Nat → Nat} {known depth : Nat} {p : Proof}
    (hb : ∀ f i, Holds truth (base f i)) (hk : AllFalse truth known)
    (hp : p.check base known depth = true) : False := by
  have := (p.run_all hb hk (Tree.empty_all truth depth 0)).get 0
  rw [Nat.eq_of_beq_eq_true hp] at this
  exact not_holds_zero this

end Matchmark.Prove.Sat
