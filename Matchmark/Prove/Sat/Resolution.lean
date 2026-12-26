/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-!
# Resolution, in a form that Lean's kernel checks quickly

A SAT solver shows that some conditions contradict each other by resolution: from "p or c" and
"not p or r" follows "c or r", and so on until nothing is left. Here every clause that is found on
the way is `Derived`: it comes with the proof that it follows from the clauses of the problem. A
list of steps then becomes one term of Lean. Lean's kernel only has to look at its type, and to
compute that the last clause is empty.

It computes quickly with natural numbers, so everything here is a number. A literal is a number, and
literals `k` and `k ^^^ 32` are each other's opposites. A clause, which says that at least one of its
literals is true, is the number with exactly the bits of its literals set.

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

/-- A clause that always holds. -/
def always : Nat := 0x100000001

theorem holds_always (t : Truth) : Holds t always := by
  cases h : t.lit 0
  · exact ⟨32, by decide, by have := t.opposite 0; simpa [h] using this⟩
  · exact ⟨0, by decide, h⟩

/-- The clause that has only the literal `p`. -/
def only (p : Nat) : Nat := Nat.shiftLeft 1 p

/-- The clause that has only the opposite of `p`. -/
def onlyNot (p : Nat) : Nat := Nat.shiftLeft 1 (Nat.xor p 32)

/--
What follows from the clauses `c` and `r` by cases on literal `p`: `c` without the opposite of `p`,
and `r` without `p`. This is true for any `p`, so nobody has to check that `p` is really in the clauses.

This is a notation and not a definition, because the kernel would have to unfold a definition each time.
-/
local notation "resolvent(" c ", " r ", " p ")" => Nat.lor (Nat.xor c (onlyNot p)) (Nat.xor r (only p))

theorem holds_resolvent {t : Truth} {c r : Nat} (p : Nat) (hc : Holds t c) (hr : Holds t r) :
    Holds t resolvent(c, r, p) := by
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

/-- All literals in this number are false. -/
def AllFalse (t : Truth) (known : Nat) : Prop := ∀ k, known.testBit k = true → t.lit k = false

/-- A clause holds without the literals that are known to be false. -/
theorem holds_drop {t : Truth} {c known : Nat} (hk : AllFalse t known) (hc : Holds t c) :
    Holds t (Nat.xor c (Nat.land c known)) := by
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
theorem holds_more {t : Truth} {c : Nat} (more : Nat) (hc : Holds t c) : Holds t (Nat.lor c more) := by
  show Holds t (c ||| more)
  obtain ⟨i, hi, li⟩ := hc
  exact ⟨i, by simp [Nat.testBit_or, hi], li⟩

/-- Goes on with a number after computing it. -/
noncomputable def force {α : Type} (n : Nat) (go : Nat → α) : α :=
  n.rec (go 0) (fun m _ => go (Nat.succ m))

theorem force_eq {α : Type} (n : Nat) (go : Nat → α) : force n go = go n := by
  cases n <;> rfl

/--
The clause holds whenever those of the problem do and the literals in `known` are false. Clause
number `i` in family `f` of the problem is `base f i`.
-/
def Follows (base : Nat → Nat → Nat) (known clause : Nat) : Prop :=
  ∀ t : Truth, (∀ f i, Holds t (base f i)) → AllFalse t known → Holds t clause

/-- A clause with the proof that it follows from the problem. -/
structure Derived (base : Nat → Nat → Nat) (known : Nat) where
  clause : Nat
  follows : Follows base known clause

namespace Derived

variable {base : Nat → Nat → Nat} {known : Nat}

/-- A clause of the problem. -/
noncomputable def given (f i : Nat) : Derived base known where
  clause := base f i
  follows := fun _ holds _ => holds f i

/-- Resolves `c`, which has the opposite of `p`, with `r`, which has `p`. -/
noncomputable def resolve (c r : Derived base known) (p : Nat) : Derived base known where
  clause := resolvent(c.clause, r.clause, p)
  follows := fun t hb hk => holds_resolvent p (c.follows t hb hk) (r.follows t hb hk)

/-- Two resolutions in one go: the kernel is faster with fewer and longer formulas. -/
noncomputable def resolve₂ (c r : Derived base known) (p : Nat) (r' : Derived base known) (p' : Nat) :
    Derived base known where
  clause := resolvent(resolvent(c.clause, r.clause, p), r'.clause, p')
  follows := ((c.resolve r p).resolve r' p').follows

/-- Four resolutions in one go. -/
noncomputable def resolve₄ (c r : Derived base known) (p : Nat) (r' : Derived base known) (p' : Nat)
    (r'' : Derived base known) (p'' : Nat) (r''' : Derived base known) (p''' : Nat) :
    Derived base known where
  clause :=
    resolvent(resolvent(resolvent(resolvent(c.clause, r.clause, p), r'.clause, p'), r''.clause, p''),
      r'''.clause, p''')
  follows := ((c.resolve₂ r p r' p').resolve₂ r'' p'' r''' p''').follows

/--
The end of a step: leaves out the literals in `known`, and puts the number of the step in.

The number changes nothing. It goes into the lowest 32 bits, which are literals of the first row. That
row is `x0`, so they are in `known`, and the next step that uses the clause leaves them out again.
But it makes the programs that check proofs fast. They keep what they have computed in tables, and
sort a number in by its last 64 bits. Without the step's number those are zero in nearly all clauses.
-/
noncomputable def finish (c : Derived base known) (step : Nat) : Derived base known where
  clause := Nat.lor (Nat.xor c.clause (Nat.land c.clause known)) step
  follows := fun t hb hk => holds_more step (holds_drop hk (c.follows t hb hk))

/-- Goes on with a derived clause after computing it. -/
noncomputable def force {α : Type} (c : Derived base known) (go : Derived base known → α) : α :=
  c.clause.rec (motive := fun n => Follows base known n → α) (fun follows => go ⟨0, follows⟩)
    (fun n _ follows => go ⟨Nat.succ n, follows⟩) c.follows

end Derived

/-- Goes on with a pair after computing its first level. -/
noncomputable def forcePair {α β γ : Type} (pair : α × β) (go : α × β → γ) : γ :=
  pair.rec fun a b => go (a, b)

end Matchmark.Prove.Sat
