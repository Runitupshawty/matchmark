/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Statement
import Matchmark.Prove.Sat.Paths

/-!
# Rows for values that a proof names

The rows of `Paths` are those of the code: what its instructions calculate. A proof of loops in step needs more of
them, such as for `x10 + 4 * k` with `k` the steps done, and for whether two addresses are the same. They come from the
same instructions, done in registers that nothing else reads.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32
open InStep (Term Linear Count Now)

/-! ## Values that the rows calculate -/

/-- A value from the registers at the start, `k`, the steps done, and the sums of the first and the last `k` words. -/
inductive Expr
  | reg (r : Reg)
  | count (c : Count)
  | const (w : Word)
  | op (o : Op) (a b : Expr)
  /-- `o` on `a` and a number in the instruction -/
  | imm (o : Op) (a : Expr) (w : Word)

def Expr.eval (s : Regs) (now : Now) : Expr → Word
  | .reg r => read s r
  | .count c => now c
  | .const w => w
  | .op o a b => o.eval (a.eval s now) (b.eval s now)
  | .imm o a w => o.eval (a.eval s now) w

/-- The power of two that a number is, below 32. -/
def powerOf (w : Word) : Option Nat := (List.range 32).find? fun j => BitVec.ofNat 32 (2 ^ j) == w

theorem powerOf_eq {w : Word} {j : Nat} (h : powerOf w = some j) : BitVec.ofNat 32 (2 ^ j) = w ∧ j < 32 := by
  unfold powerOf at h
  have found := List.find?_some h
  have mem := List.mem_of_find?_eq_some h
  simp only [beq_iff_eq, List.mem_range] at found mem
  exact ⟨found, mem⟩

/-- `e` times a number that is zero, a power of two, or a power of two below zero. -/
def times (f : Word) (e : Expr) : Option Expr :=
  if f = 0#32 then some (.const 0#32) else
  match powerOf f with
  | some j => some (.imm .sll e (.ofNat 32 j))
  | none =>
    match powerOf (0#32 - f) with
    | some j => some (.op .sub (.const 0#32) (.imm .sll e (.ofNat 32 j)))
    | none => none

/-- An amount below 32 is the same after the mask that shifts take. -/
theorem amount_eq {j : Nat} (hj : j < 32) : (BitVec.ofNat 32 j &&& 31#32) = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have : j % 4294967296 = j := Nat.mod_eq_of_lt (by omega)
  rw [this]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 5) (by omega)

theorem shift_eval (x : Word) {j : Nat} (hj : j < 32) : Op.eval .sll x (.ofNat 32 j) = BitVec.ofNat 32 (2 ^ j) * x := by
  simp only [Op.eval, amount_eq hj]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mod_eq_of_lt (show j < 4294967296 by omega)]
  rw [Nat.mul_comm]

theorem times_eval {f : Word} {e e' : Expr} (h : times f e = some e') (s : Regs) (now : Now) :
    e'.eval s now = f * e.eval s now := by
  unfold times at h
  split at h
  · rename_i zero
    cases h
    simp [Expr.eval, zero]
  split at h
  · rename_i j hj
    cases h
    obtain ⟨rfl, lt⟩ := powerOf_eq hj
    exact shift_eval _ lt
  · split at h
    · rename_i j hj
      cases h
      obtain ⟨eq, lt⟩ := powerOf_eq hj
      have := shift_eval (e.eval s now) lt
      simp only [Expr.eval, Op.eval] at this ⊢
      rw [this, eq]
      simp [BitVec.sub_eq_add_neg, BitVec.neg_mul]
    · cases h

/-- `sum` and `e` times a number, if the number is as for `times`. Zero adds nothing. -/
def plus (sum : Expr) (f : Word) (e : Expr) : Option Expr :=
  if f = 0#32 then some sum else (times f e).map (.op .add sum)

theorem plus_eval {sum : Expr} {f : Word} {e e' : Expr} (h : plus sum f e = some e') (s : Regs) (now : Now) :
    e'.eval s now = sum.eval s now + f * e.eval s now := by
  unfold plus at h
  split at h
  · rename_i zero
    cases h
    simp [zero]
  · obtain ⟨term, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Expr.eval, Op.eval, times_eval ht]

/-- A term as such an expression, if its factor is as for `times`. -/
def ofTerm (t : Term) : Option Expr :=
  if t.shift = 0 then times t.factor (.reg t.reg)
  else if t.shift < 32 then times t.factor (.imm .srl (.reg t.reg) (.ofNat 32 t.shift))
  else none

theorem ofTerm_eval {t : Term} {e : Expr} (h : ofTerm t = some e) (s : Regs) (now : Now) :
    e.eval s now = t.eval s := by
  unfold ofTerm at h
  split at h
  · rename_i zero
    simp [times_eval h, Expr.eval, Term.eval, zero]
  split at h
  · rename_i small
    have amount : (BitVec.ofNat 32 t.shift).toNat = t.shift := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [times_eval h, Expr.eval, Term.eval, Op.eval, amount_eq small, BitVec.ushiftRight_eq', amount]
  · cases h

/-- A value of `InStep` as such an expression, if each factor is zero, a power of two, or a power of two below zero. -/
def ofLinear (v : Linear) : Option Expr := do
  let sum ← v.terms.foldlM (fun sum t => (ofTerm t).map (.op .add sum)) (.const 0#32)
  let sum ← plus (.op .add sum (.const v.constant)) v.perRound (.count .done)
  let sum ← plus sum v.forward (.count .forward)
  plus sum v.backward (.count .backward)

theorem ofLinear_eval {v : Linear} {e : Expr} (h : ofLinear v = some e) (s : Regs) (now : Now) :
    e.eval s now = v.eval s now := by
  have terms (ts : List Term) (start : Expr) (sum : Expr)
      (h : ts.foldlM (fun sum t => (ofTerm t).map (.op .add sum)) start = some sum) :
      sum.eval s now = ts.foldl (fun sum t => sum + t.eval s) (start.eval s now) := by
    induction ts generalizing start with
    | nil =>
      cases h
      rfl
    | cons t rest ih =>
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, ⟨term, ht, rfl⟩, h⟩ := h
      rw [ih _ h, List.foldl_cons]
      simp [Expr.eval, Op.eval, ofTerm_eval ht]
  simp only [ofLinear, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sum, hs, one, h1, two, h2, h⟩ := h
  simp only [plus_eval h, plus_eval h2, plus_eval h1, Expr.eval, Op.eval, terms _ _ _ hs, Linear.eval]

/-! ## Rows for values -/

/-- Registers 1 and 2 in rows `x` and `y`, the others as in `base`. -/
def twoRows (base : Rows) (x y : Nat) : Rows := setRow (setRow base 1#5 x) 2#5 y

/-- A row with the result of `o` on the numbers in rows `x` and `y`. `base` has the registers at the start. -/
def Paths.calc (s : Paths) (base : Rows) (o : Op) (x y : Nat) : Option (Nat × Paths) :=
  (Sat.step (s.state (twoRows base x y)) (.reg o 3#5 1#5 2#5)).map fun t => (t.row 3, s.having t)

/-- A row with the result of `o` on the number in row `x` and `w`. `base` has the registers at the start. -/
def Paths.calcImm (s : Paths) (base : Rows) (o : Op) (x : Nat) (w : Word) : Option (Nat × Paths) :=
  (Sat.step (s.state (setRow base 1#5 x)) (.imm o 3#5 1#5 w)).map fun t => (t.row 3, s.having t)

/-- A row with this number. -/
def Paths.numberRow (s : Paths) (base : Rows) (w : Word) : Option (Nat × Paths) :=
  (Sat.step (s.state base) (.lui 3#5 w)).map fun t => (t.row 3, s.having t)

/-- A row with the value of `e`, with each number of `Now` in the row that `k` gives. -/
def Paths.expr (s : Paths) (base : Rows) (k : Count → Nat) : Expr → Option (Nat × Paths)
  | .reg r => some (base r.toNat, s)
  | .count c => some (k c, s)
  | .const w => s.numberRow base w
  | .op o a b =>
    match s.expr base k a with
    | none => none
    | some (x, s) =>
      match s.expr base k b with
      | none => none
      | some (y, s) => s.calc base o x y
  | .imm o a w =>
    match s.expr base k a with
    | none => none
    | some (x, s) => s.calcImm base o x w

/-- A new row, about which there are no clauses. -/
def Paths.fresh (s : Paths) : Nat × Paths := (s.next, { s with next := s.next + 1 })

/-- Row `z` holds `w`. -/
def Paths.knowing (s : Paths) (z : Nat) (w : Word) : Paths := { s with known := .value z w :: s.known }

/-- Row `z` holds a multiple of `n`. -/
def Paths.multiple (s : Paths) (z n : Nat) : Paths := { s with known := .multiple z n :: s.known }

section Values

variable {s s' : Paths} {vs : List Word} {course : Course}

theorem Paths.calc_holds {base : Rows} {r : Regs} {o : Op} {x y z : Nat} {a b : Word} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hx : Puts vs x a) (hy : Puts vs y b)
    (h : s.calc base o x y = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (o.eval a b) := by
  unfold Paths.calc at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have two (i : Reg) : Puts vs (twoRows base x y i.toNat) (read (write (write r 1#5 a) 2#5 b) i) :=
    fun rows hr => setRow_fits (fun i => setRow_fits (fun i => regs i rows hr) (hx rows hr) i) (hy rows hr) i
  have ⟨sound', fits⟩ := Paths.having_holds sound two ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write] using this

theorem Paths.calcImm_holds {base : Rows} {r : Regs} {o : Op} {x z : Nat} {a w : Word} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hx : Puts vs x a)
    (h : s.calcImm base o x w = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (o.eval a w) := by
  unfold Paths.calcImm at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have one (i : Reg) : Puts vs (setRow base 1#5 x i.toNat) (read (write r 1#5 a) i) :=
    fun rows hr => setRow_fits (fun i => regs i rows hr) (hx rows hr) i
  have ⟨sound', fits⟩ := Paths.having_holds sound one ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write] using this

theorem Paths.numberRow_holds {base : Rows} {r : Regs} {w : Word} {z : Nat} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (h : s.numberRow base w = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z w := by
  unfold Paths.numberRow at h
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have ⟨sound', fits⟩ := Paths.having_holds sound regs ht
  refine ⟨_, List.prefix_append .., sound', rfl, fun rows hr => ?_⟩
  have := (fits rows hr).row 3#5
  simpa [exec, read_write] using this

theorem Paths.expr_holds {base : Rows} {r : Regs} {k : Count → Nat} {z : Nat} {now : Now} (e : Expr)
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hk : ∀ c, Puts vs (k c) (now c))
    (h : s.expr base k e = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (e.eval r now) := by
  induction e generalizing s vs z s' with
  | reg i =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, regs i⟩
  | count c =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, hk c⟩
  | const w => exact numberRow_holds sound regs h
  | op o a b iha ihb =>
    simp only [Paths.expr] at h
    split at h
    · cases h
    · rename_i x s1 ha
      split at h
      · cases h
      · rename_i y s2 hb
        obtain ⟨vs1, le1, sound1, places1, hx⟩ := iha sound regs hk ha
        obtain ⟨vs2, le2, sound2, places2, hy⟩ :=
          ihb sound1 (fun i => (regs i).mono le1) (fun c => (hk c).mono le1) hb
        obtain ⟨vs3, le3, sound3, places3, hz⟩ :=
          calc_holds sound2 (fun i => (regs i).mono (le1.trans le2)) (hx.mono le2) hy h
        exact ⟨vs3, le1.trans (le2.trans le3), sound3, places3.trans (places2.trans places1), hz⟩
  | imm o a w iha =>
    simp only [Paths.expr] at h
    split at h
    · cases h
    · rename_i x s1 ha
      obtain ⟨vs1, le1, sound1, places1, hx⟩ := iha sound regs hk ha
      obtain ⟨vs2, le2, sound2, places2, hz⟩ := calcImm_holds sound1 (fun i => (regs i).mono le1) hx h
      exact ⟨vs2, le1.trans le2, sound2, places2.trans places1, hz⟩

theorem Paths.multiple_holds {z n : Nat} {w : Word} (sound : s.Sound vs course) (hz : Puts vs z w)
    (h : w.toNat % n = 0) : (s.multiple z n).Sound vs course := by
  have := sound.more (more := []) (fs := []) (ks := [.multiple z n]) (sums := s.sums) (facts := s.facts) (by simp)
    (fun rows hr k hk => by
      cases List.mem_singleton.1 hk
      exact Known.multiple_holds (by rwa [hz rows (by simpa using hr)]))
    (fun rows hr => sound.sums rows (by simpa using hr)) (fun d hd => .inr hd)
  simpa [Paths.multiple] using this

/-- `2 ^ j * k` shifted to the right by `j` is `k`. -/
theorem srl_scaled {j : Nat} {k v : Word} (hj : j < 32) (h : 2 ^ j * k.toNat = v.toNat) :
    Op.eval .srl v (.ofNat 32 j) = k := by
  apply BitVec.eq_of_toNat_eq
  simp only [Op.eval, amount_eq hj, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega), Nat.shiftRight_eq_div_pow, ← h]
  exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)

theorem Paths.fresh_holds (sound : s.Sound vs course) (v : Word) :
    s.fresh.2.Sound (vs ++ [v]) course ∧ s.fresh.2.places = s.places ∧ Puts (vs ++ [v]) s.fresh.1 v := by
  refine ⟨sound.add (more := [v]) (fs := []) (by simp) fun d hd => .inr hd, rfl, fun rows hr => ?_⟩
  rw [Paths.fresh, sound.next]
  exact hr.behind (j := 0) (by simp)

theorem Paths.knowing_holds {z : Nat} {w : Word} (sound : s.Sound vs course) (hz : Puts vs z w) :
    (s.knowing z w).Sound vs course := by
  have := sound.more (more := []) (fs := []) (ks := [.value z w]) (sums := s.sums) (facts := s.facts) (by simp)
    (fun rows hr k hk => by
      cases List.mem_singleton.1 hk
      exact Known.value_holds (hz rows (by simpa using hr)))
    (fun rows hr => sound.sums rows (by simpa using hr)) (fun d hd => .inr hd)
  simpa [Paths.knowing] using this

end Values

end Matchmark.Prove.Sat
