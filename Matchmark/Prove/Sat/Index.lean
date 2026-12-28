/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/

/-!
# Finding things by a number

For every instruction the search asks whether the same was calculated before. If all results were in one
list, Lean's kernel would spend most of its time going through it. An `Index` has many short lists instead.
Two things are in the same one if their numbers end in the same bits.

So the list for a number can have other things in it too, and whoever looks for something still has to
compare. All that the proofs need to know is that nothing comes out of an index that was not put in.

Where every number stands for one thing, such as the row of a register, `find` does the comparing.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

/-- Things that can be found by a number. -/
inductive Index (α : Type) where
  | list (all : List α)
  /-- those with an even number and those with an odd one, both by half of the number -/
  | halves (even odd : Index α)

namespace Index

variable {α : Type}

/-- `2 ^ depth` lists with nothing in them. -/
def lists : (depth : Nat) → Index α
  | 0 => .list []
  | depth + 1 => .halves (lists depth) (lists depth)

/-- Nothing yet. -/
def empty : Index α := lists 8

/--
The list for this number. Like `add`, it is written for Lean's kernel, which gets through a level in two steps.
With `match`, `bif`, `%` and `/` it takes ten.
-/
noncomputable def get (t : Index α) : (number : Nat) → List α :=
  Index.rec (motive := fun _ => Nat → List α) (fun all _ => all)
    (fun _ _ even odd number =>
      Bool.rec (odd (number.div 2)) (even (number.div 2)) ((number.mod 2).beq 0)) t

/-- One more thing, with this number. -/
noncomputable def add (a : α) (t : Index α) : (number : Nat) → Index α :=
  Index.rec (motive := fun _ => Nat → Index α) (fun all _ => .list (a :: all))
    (fun even odd addToEven addToOdd number =>
      Bool.rec (.halves even (addToOdd (number.div 2))) (.halves (addToEven (number.div 2)) odd)
        ((number.mod 2).beq 0)) t

/-- `get` for compiled code -/
def getCompiled : Index α → (number : Nat) → List α
  | .list all, _ => all
  | .halves even odd, number =>
    if number % 2 = 0 then even.getCompiled (number / 2) else odd.getCompiled (number / 2)

/-- `add` for compiled code -/
def addCompiled (a : α) : Index α → (number : Nat) → Index α
  | .list all, _ => .list (a :: all)
  | .halves even odd, number =>
    if number % 2 = 0 then .halves (even.addCompiled a (number / 2)) odd
    else .halves even (odd.addCompiled a (number / 2))

theorem get_halves (even odd : Index α) (number : Nat) : (halves even odd).get number =
    if number % 2 = 0 then even.get (number / 2) else odd.get (number / 2) := by
  change Bool.rec (motive := fun _ => List α) _ _ ((number % 2).beq 0) = _
  rcases Nat.mod_two_eq_zero_or_one number with h | h <;> rw [h] <;> rfl

theorem add_halves (a : α) (even odd : Index α) (number : Nat) : (halves even odd).add a number =
    if number % 2 = 0 then .halves (even.add a (number / 2)) odd else .halves even (odd.add a (number / 2)) := by
  change Bool.rec (motive := fun _ => Index α) _ _ ((number % 2).beq 0) = _
  rcases Nat.mod_two_eq_zero_or_one number with h | h <;> rw [h] <;> rfl

@[csimp] theorem get_eq_getCompiled : @get = @getCompiled := by
  funext α t number
  induction t generalizing number with
  | list => rfl
  | halves even odd iheven ihodd => rw [get_halves, getCompiled, iheven, ihodd]

@[csimp] theorem add_eq_addCompiled : @add = @addCompiled := by
  funext α a t number
  induction t generalizing number with
  | list => rfl
  | halves even odd iheven ihodd => rw [add_halves, addCompiled, iheven, ihodd]

/-- Everything in it. What was put in with two numbers is there twice. -/
def all : Index α → List α
  | .list all => all
  | .halves even odd => even.all ++ odd.all

instance : Membership α (Index α) := ⟨fun t a => a ∈ t.all⟩

theorem mem_def {t : Index α} {a : α} : a ∈ t ↔ a ∈ t.all := .rfl

@[simp] theorem not_mem_empty {a : α} : ¬ a ∈ (empty : Index α) := by
  have (depth : Nat) : (lists depth : Index α).all = [] := by
    induction depth with
    | zero => rfl
    | succ depth ih => simp [lists, all, ih]
  simp [mem_def, empty, this]

theorem mem_of_mem_get {t : Index α} {number : Nat} {a : α} (h : a ∈ t.get number) : a ∈ t := by
  induction t generalizing number with
  | list => exact h
  | halves even odd iheven ihodd =>
    rw [get_halves] at h
    split at h
    · exact List.mem_append.2 (.inl (iheven h))
    · exact List.mem_append.2 (.inr (ihodd h))

theorem mem_add {t : Index α} {number : Nat} {a b : α} (h : b ∈ t.add a number) : b = a ∨ b ∈ t := by
  induction t generalizing number with
  | list => exact List.mem_cons.1 h
  | halves even odd iheven ihodd =>
    rw [add_halves] at h
    split at h <;> rcases List.mem_append.1 h with h | h
    · exact (iheven h).imp id (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ h)
    · exact .inr (List.mem_append_left _ h)
    · exact (ihodd h).imp id (List.mem_append_right _)

/--
The first thing in a list with this property. This is `List.find?`, written for Lean's kernel in the same way as `get`.
-/
noncomputable def first.{u} {α : Type u} (property : α → Bool) (all : List α) : Option α :=
  List.rec none (fun a _ later => Bool.rec later (some a) (property a)) all

@[csimp] theorem first_eq_find? : @first = @List.find? := by
  funext α property all
  induction all with
  | nil => rfl
  | cons a all ih =>
    change Bool.rec (motive := fun _ => Option α) (first property all) (some a) (property a) = _
    rw [ih, List.find?_cons]
    cases property a <;> rfl

theorem of_first {property : α → Bool} {all : List α} {a : α} (h : first property all = some a) :
    property a = true ∧ a ∈ all := by
  rw [first_eq_find?] at h
  exact ⟨List.find?_some h, List.mem_of_find?_eq_some h⟩

/-! ## One thing for every number -/

/-- What was put in last with exactly this number. -/
noncomputable def find (t : Index (α × Nat)) (number : Nat) : Option α :=
  -- `Prod.rec` hands on the thing itself, and not "the first part of that pair"
  List.rec none (fun e _ later => Prod.rec (fun a n => Bool.rec later (some a) (n.beq number)) e) (t.get number)

/-- `find` for compiled code -/
def findCompiled (t : Index (α × Nat)) (number : Nat) : Option α :=
  ((t.get number).find? fun e => e.2 == number).map (·.1)

@[csimp] theorem find_eq_findCompiled : @find = @findCompiled := by
  funext α t number
  unfold find findCompiled
  induction t.get number with
  | nil => rfl
  | cons e all ih =>
    change Bool.rec (motive := fun _ => Option α) _ (some e.1) (e.2.beq number) = _
    rw [ih, List.find?_cons]
    change _ = Option.map _ (match e.2.beq number with | true => some e | false => _)
    cases e.2.beq number <;> rfl

/-- From now on, `a` is what this number finds. -/
def put (t : Index (α × Nat)) (a : α) (number : Nat) : Index (α × Nat) := t.add (a, number) number

/-- Every number finds what has this place in the list. There are `2 ^ depth` short lists. -/
def ofList (depth : Nat) (all : List α) : Index (α × Nat) :=
  all.zipIdx.foldl (fun t e => t.put e.1 e.2) (lists depth)

theorem get_add_self (t : Index α) (a : α) (n : Nat) : (t.add a n).get n = a :: t.get n := by
  induction t generalizing n with
  | list => rfl
  | halves even odd iheven ihodd =>
    rw [add_halves]
    split <;> simp [get_halves, *]

theorem get_add (t : Index α) (a : α) (n m : Nat) :
    (t.add a n).get m = a :: t.get m ∨ (t.add a n).get m = t.get m := by
  induction t generalizing n m with
  | list => exact .inl rfl
  | halves even odd iheven ihodd =>
    rw [add_halves]
    by_cases hm : m % 2 = 0 <;> split <;> simp [get_halves, hm, iheven, ihodd]

theorem find_put (t : Index (α × Nat)) (a : α) (i j : Nat) :
    (t.put a i).find j = if j = i then some a else t.find j := by
  rw [find_eq_findCompiled, findCompiled, findCompiled, put]
  by_cases h : j = i
  · subst h
    simp [get_add_self]
  · have h' : ¬ i = j := fun e => h e.symm
    rcases get_add t (a, i) i j with e | e <;> simp [e, h, h']

theorem find_ofList (depth : Nat) (all : List α) (i : Nat) : (ofList depth all).find i = all[i]? := by
  have nothing : (lists depth : Index (α × Nat)).find i = none := by
    have : (lists depth : Index (α × Nat)).get i = [] := by
      induction depth generalizing i with
      | zero => rfl
      | succ depth ih => rw [lists, get_halves, ih, ite_self]
    simp [find_eq_findCompiled, findCompiled, this]
  have (k : Nat) (t : Index (α × Nat)) : ((all.zipIdx k).foldl (fun t e => t.put e.1 e.2) t).find i =
      if i < k then t.find i else (all[i - k]?).or (t.find i) := by
    induction all generalizing k t with
    | nil => simp
    | cons a rest ih =>
      simp only [List.zipIdx_cons, List.foldl_cons, ih, find_put]
      rcases Nat.lt_trichotomy i k with h | h | h
      · simp [h, Nat.lt_succ_of_lt h, Nat.ne_of_lt h]
      · subst h
        simp
      · have : i - k = i - (k + 1) + 1 := by omega
        simp [this, Nat.not_lt_of_lt h, Nat.not_lt.2 h, Nat.ne_of_gt h]
  simpa [ofList, nothing] using this 0 (lists depth)

end Index

/-- The smallest `depth` with `count ≤ 2 ^ depth`. With it, `count` numbers in a row have a list each. -/
def depthFor (count : Nat) : Nat := if count ≤ 1 then 0 else (count - 1).log2 + 1

/--
`go n`, with the number worked out first. Lean's kernel puts off work until something needs it. If a number
is only handed on many times, it turns into a long chain of such work, and every reader goes along all of it.
-/
noncomputable def ready {α : Type} (n : Nat) (go : Nat → α) : α :=
  Nat.rec (go 0) (fun m _ => go m.succ) n

theorem ready_eq {α : Type} (n : Nat) (go : Nat → α) : ready n go = go n := by
  cases n <;> rfl

/-- `go t`, with the table worked out first, for the same reason. -/
noncomputable def Index.ready {α β : Type} (t : Index α) (go : Index α → β) : β :=
  Index.rec (fun all => go (.list all)) (fun even odd _ _ => go (.halves even odd)) t

theorem Index.ready_eq {α β : Type} (t : Index α) (go : Index α → β) : t.ready go = go t := by
  cases t <;> rfl

/-- `ready` for compiled code, which has nothing to work out first -/
def readyCompiled {α : Type} (n : Nat) (go : Nat → α) : α := go n

/-- `Index.ready` for compiled code -/
def Index.readyCompiled {α β : Type} (t : Index α) (go : Index α → β) : β := go t

@[csimp] theorem ready_eq_readyCompiled : @ready = @readyCompiled := by
  funext α n go
  exact ready_eq n go

@[csimp] theorem Index.ready_eq_readyCompiled : @Index.ready = @Index.readyCompiled := by
  funext α β t go
  exact t.ready_eq go

end Matchmark.Prove.Sat
