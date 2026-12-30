/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.CallCheck
import Matchmark.Prove.Variables

/-!
# A check that shows `Different` for code whose variables moved

`different_of_check` turns one evaluation into a proof of `Variables.Claim.Different`. It is the check of
`Matchmark/Prove/CallCheck.lean` with the variables of a claim: values that hold an address are the same if they are
addresses of the same byte, and each variable has its bytes at another address on each side.

An example has numbers for the left side only. `acrossState` and `acrossAnswer` make those of the right side from
them: a byte of a variable goes to its place on the right, and an address of such a byte becomes its address on the
right. Bytes outside of all variables stay, so there is nothing to check for them. All else is checked.
-/

set_option autoImplicit false

namespace Matchmark.Prove.VariableCheck

open RV32 Variables CallRuns CallCheck

/-! ## From the left side to the right side -/

/-- The address on the right of the byte that has this address on the left. Outside of all variables it stays. -/
def across (V : List Variable) (a : Word) : Word :=
  match V.find? fun x => (a - x.left).toNat < x.size with
  | some x => x.right + (a - x.left)
  | none => a

/-- Memory on the right that holds the same as `m` on the left -/
def acrossMem (V : List Variable) (m : Mem) (b : Word) : BitVec 8 :=
  match V.find? fun x => (b - x.right).toNat < x.size with
  | none => m b
  | some x =>
    let n := (b - x.right).toNat
    match x.words.find? fun o => o ≤ n ∧ n < o + 4 with
    | none => m (x.left + (b - x.right))
    | some o => (across V (readMem m (x.left + .ofNat 32 o) 4)).extractLsb' (8 * (n - o)) 8

theorem acrossMem_elsewhere {V : List Variable} (m : Mem) {a : Word} (h : Elsewhere V a) : acrossMem V m a = m a := by
  have none : V.find? (fun x => (a - x.right).toNat < x.size) = none := by
    refine List.find?_eq_none.2 fun x hx inside => (h x hx).2 ?_
    simp only [decide_eq_true_eq] at inside
    exact inside
  simp only [acrossMem, none]

/-- The state on the right at the start, for this one on the left -/
def acrossState (c : Variables.Claim) (s : State) : State where
  regs i :=
    if i = 3#5 then (c.gp.map (·.2)).getD (s.regs i)
    else if i ∈ c.function.addressArgs then across c.variables (s.regs i)
    else s.regs i
  mem := acrossMem c.variables s.mem

/-- An answer on the left. Constants keep the bytes that they have at the start. -/
def keepConstants (V : List Variable) (start : Mem) (answer : Answer) : Answer :=
  { answer with
    byte := fun a =>
      if V.any fun x => x.kind == .constant && (a - x.left).toNat < x.size then start a else answer.byte a }

/-- What the function `f` answers on the right when it answers this on the left -/
def acrossAnswer (V : List Variable) (f : Function) (answer : Answer) : Answer where
  register i := if i ∈ f.addressResults then across V (answer.register i) else answer.register i
  byte := acrossMem V answer.byte
  part := answer.part

/-! ## The checks -/

attribute [-instance] BitVec.instDecidableForallBitVec BitVec.instDecidableExistsBitVec
  BitVec.instDecidableForallBitVecSucc BitVec.instDecidableExistsBitVecSucc
  BitVec.instDecidableForallBitVecZero BitVec.instDecidableExistsBitVecZero

theorem offset_of_eq {a base : Word} {n : Nat} (h : a = base + .ofNat 32 n) : a - base = .ofNat 32 n := by
  subst h
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem eq_of_offset (a base : Word) : a = base + .ofNat 32 (a - base).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem toNat_ofNat_le (n : Nat) : (BitVec.ofNat 32 n).toNat ≤ n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_le _ _

instance (V : List Variable) (a : Word) : Decidable (Elsewhere V a) := by
  unfold Elsewhere
  infer_instance

instance (V : List Variable) (S T : Calls.Stack) (a : Word) : Decidable (Outside V S T a) := by
  unfold Outside
  infer_instance

theorem sameAddress_iff {V : List Variable} {a b : Word} : SameAddress V a b ↔
    (∃ x ∈ V, a - x.left = b - x.right ∧ (a - x.left).toNat < x.size) ∨ (a = b ∧ Elsewhere V a) := by
  constructor
  · intro h
    cases h with
    | @«variable» x hx n hn =>
      refine .inl ⟨x, hx, ?_, ?_⟩
      · rw [offset_of_eq rfl, offset_of_eq rfl]
      · rw [offset_of_eq rfl]
        exact Nat.lt_of_le_of_lt (toNat_ofNat_le n) hn
    | outside h => exact .inr ⟨rfl, h⟩
  · rintro (⟨x, hx, same, inside⟩ | ⟨rfl, h⟩)
    · rw [eq_of_offset a x.left, eq_of_offset b x.right, ← same]
      exact .variable hx inside
    · exact .outside h

instance (V : List Variable) (a b : Word) : Decidable (SameAddress V a b) := decidable_of_iff _ sameAddress_iff.symm

theorem near_iff {V : List Variable} {a b : Word} : Near V a b ↔
    a = b ∨ ∃ x ∈ V, a - x.left = b - x.right ∧ (a - x.left).toNat ≤ x.size := by
  constructor
  · rintro (h | ⟨x, hx, n, hn, ha, hb⟩)
    · exact .inl h
    · refine .inr ⟨x, hx, ?_, ?_⟩
      · rw [offset_of_eq ha, offset_of_eq hb]
      · rw [offset_of_eq ha]
        exact Nat.le_trans (toNat_ofNat_le n) hn
  · rintro (h | ⟨x, hx, same, inside⟩)
    · exact .inl h
    · exact .inr ⟨x, hx, _, inside, eq_of_offset a x.left, same ▸ eq_of_offset b x.right⟩

instance (V : List Variable) (a b : Word) : Decidable (Near V a b) := decidable_of_iff _ near_iff.symm

theorem inWord_iff {V : List Variable} {a : Word} : InWord V a ↔
    ∃ x ∈ V, ∃ o ∈ x.words, (a - (x.left + .ofNat 32 o)).toNat < 4 := by
  constructor
  · rintro ⟨x, hx, o, ho, k, hk, h⟩
    refine ⟨x, hx, o, ho, ?_⟩
    rw [← add_ofNat_add] at h
    rw [offset_of_eq h]
    exact Nat.lt_of_le_of_lt (toNat_ofNat_le k) hk
  · rintro ⟨x, hx, o, ho, h⟩
    exact ⟨x, hx, o, ho, _, h, by rw [← add_ofNat_add]; exact eq_of_offset a _⟩

instance (V : List Variable) (a : Word) : Decidable (InWord V a) := decidable_of_iff _ inWord_iff.symm

instance (V : List Variable) (a : Word) : Decidable (InVariable V a) := by
  unfold InVariable
  infer_instance

instance (V : List Variable) (m n : Mem) (a b : Word) : Decidable (UnmarkedAddress V m n a b) := by
  unfold UnmarkedAddress
  infer_instance

instance (memory : List Calls.Memory) (r : Regs) (a : Word) : Decidable (Counts memory r a) := by
  unfold Counts
  infer_instance

instance (V : List Variable) (address : Bool) (v w : Word) : Decidable (SameValue V address v w) := by
  unfold SameValue
  infer_instance

instance (V : List Variable) (address : Bool) (v w : Word) : Decidable (OtherValue V address v w) := by
  unfold OtherValue
  infer_instance

instance (c : Variables.Claim) (r q : Regs) : Decidable (c.GlobalPointer r q) := by
  unfold Variables.Claim.GlobalPointer
  split <;> infer_instance

/-! A variable can have many thousand bytes. Lean's kernel looks at them by halves: a list of them is too deep for it. -/

/-- `p` holds for each `k` below `n` that is one of the `2 ^ depth` numbers from `first` on. -/
def allBelow (n : Nat) (p : Nat → Bool) : Nat → Nat → Bool
  | 0, first => decide (n ≤ first) || p first
  | depth + 1, first => decide (n ≤ first) || (allBelow n p depth first && allBelow n p depth (first + 2 ^ depth))

theorem allBelow_iff {n : Nat} {p : Nat → Bool} (depth : Nat) :
    ∀ {first : Nat}, allBelow n p depth first = true ↔ ∀ k, first ≤ k → k < first + 2 ^ depth → k < n → p k = true := by
  induction depth with
  | zero =>
    intro first
    simp only [allBelow, Bool.or_eq_true, decide_eq_true_eq, Nat.pow_zero]
    constructor
    · intro h k from_ to_ below
      obtain rfl : k = first := by omega
      exact h.resolve_left (by omega)
    · intro h
      by_cases below : n ≤ first
      · exact .inl below
      · exact .inr (h first (Nat.le_refl _) (by omega) (by omega))
  | succ depth ih =>
    intro first
    simp only [allBelow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, Nat.pow_succ]
    constructor
    · rintro (h | ⟨low, high⟩) k from_ to_ below
      · omega
      · by_cases half : k < first + 2 ^ depth
        · exact low k from_ half below
        · exact high k (by omega) (by omega) below
    · intro h
      exact .inr ⟨fun k from_ to_ => h k from_ (by omega), fun k from_ to_ => h k (by omega) (by omega)⟩

/-- `p` holds for each number below `n`. -/
def Below (n : Nat) (p : Nat → Prop) : Prop := ∀ k, k < n → p k

instance (n : Nat) (p : Nat → Prop) [DecidablePred p] : Decidable (Below n p) :=
  decidable_of_iff (allBelow n (fun k => decide (p k)) (n.log2 + 1) 0 = true) <| by
    rw [allBelow_iff]
    simp only [decide_eq_true_eq, Nat.zero_add]
    exact ⟨fun h k below => h k (Nat.zero_le _) (Nat.lt_trans below Nat.lt_log2_self) below,
      fun h k _ _ below => h k below⟩

/-- Each byte of the variables that are no code, with its address on the left and on the right -/
def variablePairs (V : List Variable) : List (Word × Word) :=
  (V.filter (·.kind ≠ .code)).flatMap fun x =>
    (List.range x.size).map fun n => (x.left + .ofNat 32 n, x.right + .ofNat 32 n)

theorem mem_variablePairs {V : List Variable} {x : Variable} (hx : x ∈ V) (data : x.kind ≠ .code) {n : Nat}
    (hn : n < x.size) : (x.left + .ofNat 32 n, x.right + .ofNat 32 n) ∈ variablePairs V :=
  List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using data⟩, List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩⟩

/-- Partners that are not one address outside of the variables and stacks -/
theorem partners_of_mem {V : List Variable} {memory : List Calls.Memory} {S T : Calls.Stack} {r q : Regs}
    {x : Word × Word} (h : x ∈ pairs memory r q ++ variablePairs V) : Partners V memory S T r q x.1 x.2 := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    exact .part hp (List.mem_range.1 hn)
  · obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    obtain ⟨hy, data⟩ := List.mem_filter.1 hy
    exact .variable hy (by simpa using data) (List.mem_range.1 hn)

/-- `Claim.Apart` for one stack, in numbers -/
def ApartCheck (V : List Variable) (S : Calls.Stack) : Prop :=
  ∀ x ∈ V, x.left.toNat + x.size ≤ 2 ^ 32 ∧ x.right.toNat + x.size ≤ 2 ^ 32 ∧
    (x.left.toNat + x.size ≤ S.low ∨ S.high ≤ x.left.toNat) ∧
    (x.right.toNat + x.size ≤ S.low ∨ S.high ≤ x.right.toNat) ∧
    ∀ y ∈ V, y ≠ x →
      (x.left.toNat + x.size ≤ y.left.toNat ∨ y.left.toNat + y.size ≤ x.left.toNat) ∧
      (x.right.toNat + x.size ≤ y.right.toNat ∨ y.right.toNat + y.size ≤ x.right.toNat)

instance (V : List Variable) (S : Calls.Stack) : Decidable (ApartCheck V S) := by
  unfold ApartCheck
  infer_instance

/-- `SameMemory`, without the bytes outside of the parts and variables -/
def MemoryCheck (V : List Variable) (memory : List Calls.Memory) (r q : Regs) (m n : Mem) : Prop :=
  (∀ x ∈ pairs memory r q, m x.1 = n x.2 ∨ InWord V x.1) ∧
  (∀ x ∈ V, x.kind ≠ .code → Below x.size fun k =>
    m (x.left + .ofNat 32 k) = n (x.right + .ofNat 32 k) ∨ InWord V (x.left + .ofNat 32 k)) ∧
  ∀ x ∈ V, ∀ o ∈ x.words, SameAddress V (readMem m (x.left + .ofNat 32 o) 4) (readMem n (x.right + .ofNat 32 o) 4)

instance (V : List Variable) (memory : List Calls.Memory) (r q : Regs) (m n : Mem) :
    Decidable (MemoryCheck V memory r q m n) := by
  unfold MemoryCheck
  infer_instance

/-- The bytes that the compared function may use on either side, without those of the variables -/
def regionBytes (c : Variables.Claim) (s₀ t₀ : State) : List Word :=
  (c.function.regions s₀.regs ++ c.function.regions t₀.regs).flatMap bytes

/-- `Claim.Alike`, for the bytes that the code may have changed. `ApartCheck` is made once for all calls. -/
def AlikeCheck (c : Variables.Claim) (s₀ t₀ : State) (f : Function) (S : Calls.Stack) (s t : State) : Prop :=
  f.Ready S s.regs ∧ f.Ready S t.regs ∧
  (∀ i ∈ f.args ++ f.mayRead ++ [4#5], SameValue c.variables (f.addressAtCall i) (read s.regs i) (read t.regs i)) ∧
  c.GlobalPointer s.regs t.regs ∧
  (∀ a ∈ regionBytes c s₀ t₀, s.mem a = t.mem a ∨ ¬ Outside c.variables S S a) ∧
  MemoryCheck c.variables (f.memory.filter (·.use ≠ .fill)) s.regs t.regs s.mem t.mem ∧
  (∀ x ∈ pairs f.memory s.regs t.regs,
    x.1 = x.2 ∨ (¬ Outside c.variables S S x.1 ∧ ¬ Outside c.variables S S x.2)) ∧
  (∀ x ∈ pairs f.memory s.regs t.regs, ∀ y ∈ pairs f.memory s.regs t.regs, (x.1 = y.1 ↔ x.2 = y.2)) ∧
  ∀ x ∈ pairs f.memory s.regs t.regs, ∀ y ∈ c.variables, y.kind ≠ .code →
    ((x.1 - y.left).toNat < y.size ∨ (x.2 - y.right).toNat < y.size) → x.1 - y.left = x.2 - y.right

instance (c : Variables.Claim) (s₀ t₀ : State) (f : Function) (S : Calls.Stack) (s t : State) :
    Decidable (AlikeCheck c s₀ t₀ f S s t) := by
  unfold AlikeCheck
  infer_instance

/-- `Claim.Start` -/
def StartCheck (c : Variables.Claim) (S : Calls.Stack) (s t : State) : Prop :=
  ApartCheck c.variables S ∧ AlikeCheck c s t c.function S s t ∧ read s.regs 1#5 = read t.regs 1#5 ∧
  (∀ i ∈ allRegs, i ≠ 3#5 → i ∉ c.function.addressArgs → read s.regs i = read t.regs i) ∧
  ∀ i ∈ c.function.addressArgs, SameAddress c.variables (read s.regs i) (read t.regs i)

instance (c : Variables.Claim) (S : Calls.Stack) (s t : State) : Decidable (StartCheck c S s t) := by
  unfold StartCheck
  infer_instance

/-- The byte at `x` on the left and the one at `y` on the right count after the return, and differ. -/
def ByteDiffers (c : Variables.Claim) (r : Regs) (m n : Mem) (x y : Word) : Prop :=
  m x ≠ n y ∧ ¬ InWord c.variables x ∧ Counts c.function.memory r x ∧
    (InVariable c.variables x ∨ ¬ UnmarkedAddress c.variables m n x y)

instance (c : Variables.Claim) (r : Regs) (m n : Mem) (x y : Word) : Decidable (ByteDiffers c r m n x y) := by
  unfold ByteDiffers
  infer_instance

/-- Both sides return, and differ in what counts. -/
def ExitCheck (c : Variables.Claim) (s₀ t₀ : State) (a b : Exit) : Prop :=
  a.Aligned ∧ b.Aligned ∧ (a.target ≠ b.target ∨
    (∃ i ∈ Calls.kept ++ c.function.results, (i = 3#5 → c.gp = none) ∧
      OtherValue c.variables (c.function.addressAtReturn i) (read a.regs i) (read b.regs i)) ∨
    (∃ x ∈ pairs (c.function.memory.filter (·.use ≠ .scratch)) s₀.regs t₀.regs,
      ByteDiffers c s₀.regs a.mem b.mem x.1 x.2) ∨
    (∃ x ∈ c.variables, x.kind ≠ .code ∧ ¬ Below x.size fun k =>
      ¬ ByteDiffers c s₀.regs a.mem b.mem (x.left + .ofNat 32 k) (x.right + .ofNat 32 k)) ∨
    ∃ x ∈ c.variables, ∃ o ∈ x.words,
      ¬ Near c.variables (readMem a.mem (x.left + .ofNat 32 o) 4) (readMem b.mem (x.right + .ofNat 32 o) 4) ∧
      ∀ k < 4, Counts c.function.memory s₀.regs (x.left + .ofNat 32 (o + k)))

instance (c : Variables.Claim) (s₀ t₀ : State) (a b : Exit) : Decidable (ExitCheck c s₀ t₀ a b) := by
  unfold ExitCheck
  infer_instance

/-- Both sides call `f`, with a difference in what it reads for certain. -/
def ArgsCheck (V : List Variable) (f : Function) (S : Calls.Stack) (s t : State) : Prop :=
  f.Ready S s.regs ∧ f.Ready S t.regs ∧
  ((∃ i ∈ f.args, OtherValue V (f.addressAtCall i) (read s.regs i) (read t.regs i)) ∨
    ∃ p ∈ f.memory, p.use ≠ .fill ∧ ∃ n ∈ List.range p.size,
      s.mem ((p.region s.regs).base + .ofNat 32 n) ≠ t.mem ((p.region t.regs).base + .ofNat 32 n) ∧
      ¬ InWord V ((p.region s.regs).base + .ofNat 32 n) ∧
      (InVariable V ((p.region s.regs).base + .ofNat 32 n) ∨
        ¬ UnmarkedAddress V s.mem t.mem ((p.region s.regs).base + .ofNat 32 n) ((p.region t.regs).base + .ofNat 32 n)))

instance (V : List Variable) (f : Function) (S : Calls.Stack) (s t : State) : Decidable (ArgsCheck V f S s t) := by
  unfold ArgsCheck
  infer_instance

/-- The answers `s'` and `t'` fit the description of `f`, and the two sides agree after them. -/
def AnswerCheck (V : List Variable) (f : Function) (S : Calls.Stack) (s t s' t' : State) : Prop :=
  (∀ i ∈ Calls.kept, i ∉ f.results → read s'.regs i = read s.regs i) ∧
  (∀ i ∈ Calls.kept, i ∉ f.results → read t'.regs i = read t.regs i) ∧
  (∀ a ∈ addresses S, ¬ S.Free s.regs a → (∀ p ∈ f.memory, (p.region s.regs).Has a 1 → p.use = .read) →
    s'.mem a = s.mem a) ∧
  (∀ a ∈ addresses S, ¬ S.Free t.regs a → (∀ p ∈ f.memory, (p.region t.regs).Has a 1 → p.use = .read) →
    t'.mem a = t.mem a) ∧
  (∀ x ∈ V, x.kind = .constant →
    (Below x.size fun k => s'.mem (x.left + .ofNat 32 k) = s.mem (x.left + .ofNat 32 k)) ∧
    Below x.size fun k => t'.mem (x.right + .ofNat 32 k) = t.mem (x.right + .ofNat 32 k)) ∧
  (∀ i ∈ f.results, SameValue V (f.addressAtReturn i) (read s'.regs i) (read t'.regs i)) ∧
  MemoryCheck V (f.memory.filter (·.use ≠ .scratch)) s.regs t.regs s'.mem t'.mem ∧
  (∀ i ∈ allRegs, i ∉ Calls.kept → i ∉ f.addressResults → read s'.regs i = read t'.regs i) ∧
  (∀ a ∈ addresses S ++ f.memory.flatMap (fun p => bytes (p.region s.regs)),
    f.Leftover S s.regs a → f.Leftover S t.regs a → s'.mem a = t'.mem a)

set_option synthInstance.maxSize 512 in
instance (V : List Variable) (f : Function) (S : Calls.Stack) (s t s' t' : State) :
    Decidable (AnswerCheck V f S s t s' t') := by
  unfold AnswerCheck
  infer_instance

/-- A call that counts, an answer `s'` and `t'` that fits the description of `f`, and no difference after it -/
def LaterCheck (c : Variables.Claim) (s₀ t₀ : State) (f : Function) (S : Calls.Stack) (s t s' t' : State) : Prop :=
  AlikeCheck c s₀ t₀ f S s t ∧ f.returns = true ∧ AnswerCheck c.variables f S s t s' t'

instance (c : Variables.Claim) (s₀ t₀ : State) (f : Function) (S : Calls.Stack) (s t s' t' : State) :
    Decidable (LaterCheck c s₀ t₀ f S s t s' t') := by
  unfold LaterCheck
  infer_instance

/-- The two points differ at once: in what they call, in what a call reads, or at the end. -/
def final (c : Variables.Claim) (S : Calls.Stack) (s₀ t₀ : State) : Calls.Point → Calls.Point → Bool
  | .exit a, .exit b => decide (ExitCheck c s₀ t₀ a b)
  | .call f _ s, .exit b => decide (f.Ready S s.regs ∧ b.Aligned)
  | .exit a, .call g _ t => decide (a.Aligned ∧ g.Ready S t.regs)
  | .call f _ s, .call g _ t =>
    decide (f ≠ g ∧ f.Ready S s.regs ∧ g.Ready S t.regs) || decide (f = g ∧ ArgsCheck c.variables (c.describe f) S s t)
  | _, _ => false

/-- The state on the left after a call in the state `s` -/
def leftAfter (c : Variables.Claim) (s₀ : State) (answer : Answer) (f : Calls.Function) (S : Calls.Stack) (s : State) : State :=
  (keepConstants c.variables s₀.mem answer).after f S s

/-- The state on the right after a call in the state `t` -/
def rightAfter (c : Variables.Claim) (s₀ : State) (answer : Answer) (f : Calls.Function) (S : Calls.Stack) (t : State) : State :=
  (acrossAnswer c.variables (c.describe f) (keepConstants c.variables s₀.mem answer)).after f S t

/--
Follows both sides to the next call or the end, with at most `n` instructions on each side, and finds a difference
there or after the call. The answers are those on the left, for the calls, the first one first.
-/
def check (c : Variables.Claim) (S : Calls.Stack) (s₀ t₀ : State) (n : Nat) : List Answer → Calls.Point → Calls.Point → Bool
  | [], p, q => final c S s₀ t₀ ((c.leftSide s₀.regs).follow n p) ((c.rightSide t₀.regs).follow n q)
  | answer :: rest, p, q =>
    final c S s₀ t₀ ((c.leftSide s₀.regs).follow n p) ((c.rightSide t₀.regs).follow n q) ||
      match (c.leftSide s₀.regs).follow n p, (c.rightSide t₀.regs).follow n q with
      | .call f back s, .call g back' t =>
        decide (f = g ∧ LaterCheck c s₀ t₀ (c.describe f) S s t (leftAfter c s₀ answer f S s)
            (rightAfter c s₀ answer f S t)) &&
          check c S s₀ t₀ n rest
            ((c.leftSide s₀.regs).comeBack (read s.regs 1#5) back (leftAfter c s₀ answer f S s))
            ((c.rightSide t₀.regs).comeBack (read t.regs 1#5) back' (rightAfter c s₀ answer f S t))
      | _, _ => false

/-! ## Why the check is right -/

section Sound

variable {c : Variables.Claim} {S : Calls.Stack} {s₀ t₀ : State}

theorem after_mem {answer : Answer} {f : Calls.Function} {s : State} {a : Word} (notS : ¬ S.Has a) :
    (answer.after f S s).mem a = answer.byte a := by
  show answer.byteAfter f S s.regs a (s.mem a) = answer.byte a
  exact Answer.byteAfter_outside _ _ _ _ notS

theorem after_same {answer : Answer} {f : Calls.Function} {s t : State} {a : Word} (notS : ¬ S.Has a)
    (out : Elsewhere c.variables a) : (leftAfter c s₀ answer f S s).mem a = (rightAfter c s₀ answer f S t).mem a := by
  unfold leftAfter rightAfter
  rw [after_mem notS, after_mem notS]
  exact (acrossMem_elsewhere _ out).symm

theorem final_sound {n : Nat} {p q : Calls.Point}
    (h : final c S s₀ t₀ ((c.leftSide s₀.regs).follow n p) ((c.rightSide t₀.regs).follow n q) = true) :
    c.Differ S s₀ t₀ p q := by
  generalize hx : (c.leftSide s₀.regs).follow n p = x at h
  generalize hy : (c.rightSide t₀.regs).follow n q = y at h
  have left {x} (e : (c.leftSide s₀.regs).follow n p = x) (stops : x.stops = true) := Calls.Side.stops_of_follow stops e
  have right {y} (e : (c.rightSide t₀.regs).follow n q = y) (stops : y.stops = true) :=
    Calls.Side.stops_of_follow stops e
  cases x <;> cases y <;> simp only [final, Bool.false_eq_true] at h
  · rename_i f back s g back' t
    rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨other, ready, ready'⟩ := of_decide_eq_true h
      exact .event (left hx rfl) (right hy rfl) ready ready' (fun e => other (Option.some.inj e))
    · obtain ⟨rfl, ready, ready', differ⟩ := of_decide_eq_true h
      refine .arguments (left hx rfl) (right hy rfl) ready ready' ?_
      rcases differ with differ | ⟨p, hp, use, k, hk, differ, word, counts⟩
      · exact .inl differ
      · exact .inr ⟨p, hp, use, k, List.mem_range.1 hk, word, differ, counts⟩
  · obtain ⟨ready, aligned⟩ := of_decide_eq_true h
    exact .event (left hx rfl) (right hy rfl) ready aligned nofun
  · obtain ⟨aligned, ready⟩ := of_decide_eq_true h
    exact .event (left hx rfl) (right hy rfl) aligned ready nofun
  · rename_i a b
    obtain ⟨alignedLeft, alignedRight, differ⟩ := of_decide_eq_true h
    refine .exit (left hx rfl) (right hy rfl) alignedLeft alignedRight ?_
    rcases differ with differ | ⟨i, hi, gp, differ⟩ | ⟨x, hx, differ, word, counts, sure⟩ | ⟨x, hx, data, differ⟩ |
      ⟨x, hx, o, ho, differ, counts⟩
    · exact .inl differ
    · exact .inr (.inl ⟨i, List.mem_append.1 hi, gp, differ⟩)
    · exact .inr (.inr (.inl ⟨x.1, x.2, partners_of_mem (List.mem_append_left _ hx), word, differ, counts, sure⟩))
    · obtain ⟨k, h⟩ := Classical.not_forall.1 differ
      obtain ⟨hk, h⟩ := Classical.not_imp.1 h
      obtain ⟨differ, word, counts, sure⟩ := Classical.not_not.1 h
      exact .inr (.inr (.inl ⟨_, _, .variable hx data hk, word, differ, counts, sure⟩))
    · exact .inr (.inr (.inr ⟨x, hx, o, ho, counts, differ⟩))

/-- Memory outside of the stack, the variables and what the code may use is the same on both sides. -/
def Agree (c : Variables.Claim) (S : Calls.Stack) (s₀ t₀ : State) (m m' : Mem) : Prop :=
  ∀ a, ¬ S.Has a → Elsewhere c.variables a → a ∉ regionBytes c s₀ t₀ → m a = m' a

theorem untouched_left {a : Word} (out : Elsewhere c.variables a) (h : a ∉ regionBytes c s₀ t₀) :
    ∀ g ∈ (c.leftSide s₀.regs).memory, ¬ g.Has a 1 := by
  intro g hg has
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    exact (out x (List.mem_filter.1 hx).1).1 has
  · exact h (List.mem_flatMap.2 ⟨g, List.mem_append_left _ hg, mem_bytes has⟩)

theorem untouched_right {a : Word} (out : Elsewhere c.variables a) (h : a ∉ regionBytes c s₀ t₀) :
    ∀ g ∈ (c.rightSide t₀.regs).memory, ¬ g.Has a 1 := by
  intro g hg has
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    exact (out x (List.mem_filter.1 hx).1).2 has
  · exact h (List.mem_flatMap.2 ⟨g, List.mem_append_right _ hg, mem_bytes has⟩)

theorem MemoryCheck.same {V : List Variable} {memory : List Calls.Memory} {r q : Regs} {m n : Mem}
    (h : MemoryCheck V memory r q m n) (outside : ∀ a, Outside V S S a → m a = n a) :
    SameMemory V memory S S r q m n := by
  refine ⟨fun a b hab word => ?_, h.2.2⟩
  cases hab with
  | part hp hn => exact (h.1 _ (mem_pairs hp hn)).resolve_right word
  | «variable» hx data hn => exact (h.2.1 _ hx data _ hn).resolve_right word
  | outside out => exact outside _ out

theorem apart_of_check (h : ApartCheck c.variables S) : c.Apart S S := Variables.Claim.apart_of_bounds h

theorem AlikeCheck.alike {f : Function} {s t : State} (h : AlikeCheck c s₀ t₀ f S s t)
    (apart : c.Apart S S) (agree : Agree c S s₀ t₀ s.mem t.mem) : c.Alike f S S s t := by
  obtain ⟨ready, ready', registers, gp, region, memory, outside, parts, offsets⟩ := h
  have shape (x) (hx : x ∈ pairs f.memory s.regs t.regs) (y)
      (hy : y ∈ pairs f.memory s.regs t.regs ++ variablePairs c.variables) : x.1 = y.1 ↔ x.2 = y.2 := by
    rcases List.mem_append.1 hy with hy | hy
    · exact parts x hx y hy
    · obtain ⟨v, hv, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
      obtain ⟨hv, data⟩ := List.mem_filter.1 hv
      have hn := Nat.lt_of_le_of_lt (toNat_ofNat_le n) (List.mem_range.1 hn)
      have offsets := offsets x hx v hv (by simpa using data)
      constructor <;> intro e
      · have e := offset_of_eq e
        have same := offsets (.inl (e ▸ hn))
        rw [eq_of_offset x.2 v.right, ← same, e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · have e := offset_of_eq e
        have same := offsets (.inr (e ▸ hn))
        rw [eq_of_offset x.1 v.left, same, e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have twin {x : Word × Word} (hx : x ∈ pairs f.memory s.regs t.regs ++ variablePairs c.variables) :
      x.1 = x.2 ∨ (¬ Outside c.variables S S x.1 ∧ ¬ Outside c.variables S S x.2) := by
    rcases List.mem_append.1 hx with hx | hx
    · exact outside x hx
    · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      have hy := (List.mem_filter.1 hy).1
      have hn := List.mem_range.1 hn
      exact .inr ⟨fun out => (out.2.2 y hy).1 (Calls.has_byte (g := y.leftBytes) hn),
        fun out => (out.2.2 y hy).2 (Calls.has_byte (g := y.rightBytes) hn)⟩
  have split {a b : Word} (h : Partners c.variables f.memory S S s.regs t.regs a b) :
      (a, b) ∈ pairs f.memory s.regs t.regs ++ variablePairs c.variables ∨ (a = b ∧ Outside c.variables S S a) := by
    cases h with
    | part hp hn => exact .inl (List.mem_append_left _ (mem_pairs hp hn))
    | «variable» hx data hn => exact .inl (List.mem_append_right _ (mem_variablePairs hx data hn))
    | outside out => exact .inr ⟨rfl, out⟩
  have beside {x : Word × Word} (hx : x ∈ pairs f.memory s.regs t.regs ++ variablePairs c.variables) {a : Word}
      (out : Outside c.variables S S a) : x.1 = a ↔ x.2 = a := by
    rcases twin hx with same | ⟨left, right⟩
    · rw [same]
    · exact ⟨fun e => absurd (e ▸ out) left, fun e => absurd (e ▸ out) right⟩
  refine ⟨ready, ready', apart, fun i hi => registers i ?_, gp, memory.same fun a out => ?_, ?_⟩
  · rcases hi with hi | hi | hi <;> simp [hi]
  · by_cases inside : a ∈ regionBytes c s₀ t₀
    · exact (region a inside).resolve_right fun h => h out
    · exact agree a out.1 out.2.2 inside
  · intro a b a' b' hab hab'
    rcases split hab with x | ⟨rfl, out⟩ <;> rcases split hab' with y | ⟨rfl, out'⟩
    · rcases List.mem_append.1 x with hx | hx
      · exact shape _ hx _ y
      rcases List.mem_append.1 y with hy | hy
      · exact ⟨fun e => ((shape _ hy _ x).1 e.symm).symm, fun e => ((shape _ hy _ x).2 e.symm).symm⟩
      · exact apart.shape (r := s.regs) (q := t.regs) a b a' b'
          (partners_of_mem (x := (a, b)) (List.mem_append_right _ hx))
          (partners_of_mem (x := (a', b')) (List.mem_append_right _ hy))
    · exact beside x out'
    · exact ⟨fun e => ((beside y out).1 e.symm).symm, fun e => ((beside y out).2 e.symm).symm⟩
    · exact Iff.rfl

theorem LaterCheck.answers {f : Calls.Function} {s t : State} {answer : Answer}
    (h : LaterCheck c s₀ t₀ (c.describe f) S s t (leftAfter c s₀ answer f S s) (rightAfter c s₀ answer f S t)) :
    c.Answers (c.describe f) S S s t (leftAfter c s₀ answer f S s) (rightAfter c s₀ answer f S t) := by
  obtain ⟨-, -, keptLeft, keptRight, stackLeft, stackRight, constants, results, memory, -, -⟩ := h
  exact ⟨⟨keptLeft, fun a has => stackLeft a (mem_addresses has)⟩,
    ⟨keptRight, fun a has => stackRight a (mem_addresses has)⟩,
    fun x hx kind a => ⟨fun has => eq_of_offset a x.left ▸ (constants x hx kind).1 _ has,
      fun has => eq_of_offset a x.right ▸ (constants x hx kind).2 _ has⟩,
    results, memory.same fun a out => after_same out.1 out.2.2⟩

theorem describe_toFunction (c : Variables.Claim) (f : Calls.Function) : (c.describe f).toFunction = f := by
  unfold Variables.Claim.describe
  cases found : c.calls.find? (·.toFunction = f) with
  | none => rfl
  | some g => simpa using List.find?_some found

theorem final_stuck (y : Calls.Point) : final c S s₀ t₀ .stuck y = false := by
  cases y <;> rfl

theorem check_stuck {n : Nat} (answers : List Answer) (q : Calls.Point) :
    check c S s₀ t₀ n answers .stuck q = false := by
  cases answers with
  | nil => simp only [check, follow_stuck, final_stuck]
  | cons answer rest => simp only [check, follow_stuck, final_stuck, Bool.false_or]

theorem check_stuck_right {n : Nat} (answers : List Answer) (p : Calls.Point) :
    check c S s₀ t₀ n answers p .stuck = false := by
  have final_right (x : Calls.Point) : final c S s₀ t₀ x .stuck = false := by
    cases x <;> rfl
  cases answers with
  | nil => simp only [check, follow_stuck, final_right]
  | cons answer rest =>
    simp only [check, follow_stuck, final_right, Bool.false_or]
    split
    · rename_i e
      cases e
    · rfl

theorem check_sound {n : Nat} (apart : c.Apart S S) (answers : List Answer) :
    ∀ {p q : Calls.Point}, Agree c S s₀ t₀ p.state.mem q.state.mem → check c S s₀ t₀ n answers p q = true →
      c.Differ S s₀ t₀ p q := by
  induction answers with
  | nil => exact fun _ h => final_sound h
  | cons answer rest ih =>
    intro p q agree h
    simp only [check, Bool.or_eq_true] at h
    rcases h with h | h
    · exact final_sound h
    generalize hx : (c.leftSide s₀.regs).follow n p = x at h
    generalize hy : (c.rightSide t₀.regs).follow n q = y at h
    cases x <;> cases y <;> simp only [Bool.false_eq_true] at h
    rename_i f back s g back' t
    obtain ⟨h, rest⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨rfl, later⟩ := of_decide_eq_true h
    have left : (c.leftSide s₀.regs).Stops p (.call f back s) := Calls.Side.stops_of_follow rfl hx
    have right : (c.rightSide t₀.regs).Stops q (.call f back' t) := Calls.Side.stops_of_follow rfl hy
    have agreeHere : Agree c S s₀ t₀ s.mem t.mem := fun a notS out notR =>
      (left.mem fun g hg _ => untouched_left out notR g hg).trans
        ((agree a notS out notR).trans (right.mem fun g hg _ => untouched_right out notR g hg).symm)
    have answers := later.answers
    obtain ⟨alike, returns, -, -, -, -, -, -, -, others, leftovers⟩ := later
    have ready := alike.1
    have same := describe_toFunction c f
    refine .later left right (alike.alike apart agreeHere) (same ▸ returns) answers
      (fun i hi hi' => others i (mem_allRegs i) hi hi')
      (fun a hs ht => leftovers a (leftover_mem ready (same.symm ▸ hs)) (same.symm ▸ hs) (same.symm ▸ ht)) (ih ?_ rest)
    rcases Calls.Side.comeBack_state (c.leftSide s₀.regs) (read s.regs 1#5) back (leftAfter c s₀ answer f S s) with e | e
    · rw [e, check_stuck] at rest
      cases rest
    rcases Calls.Side.comeBack_state (c.rightSide t₀.regs) (read t.regs 1#5) back' (rightAfter c s₀ answer f S t)
      with e' | e'
    · rw [e', check_stuck_right] at rest
      cases rest
    intro a notS out _
    rw [e, e']
    exact after_same notS out

end Sound

/--
A difference that the check finds is a proof of `Different`: the two sides run on the stack `S`, the left one from
the state `s` and the right one from the same state with what moved, the called functions answer `answers`, and each
side takes at most `n` instructions from one call to the next.
-/
theorem different_of_check {c : Variables.Claim} {S : Calls.Stack} {s : State} {n : Nat} {answers : List Answer}
    (h : (decide (StartCheck c S s (acrossState c s)) &&
      check c S s (acrossState c s) n answers (.at c.function.left [] s) (.at c.function.right [] (acrossState c s)))
        = true) : c.Different := by
  obtain ⟨start, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨apart, alike, back, registers, addresses⟩ := of_decide_eq_true start
  have apart := apart_of_check apart
  have outside : ∀ a, Elsewhere c.variables a → s.mem a = (acrossState c s).mem a :=
    fun a out => (acrossMem_elsewhere _ out).symm
  exact ⟨S, s, acrossState c s,
    ⟨alike.alike apart fun a _ out _ => outside a out, back, fun i => registers i (mem_allRegs i), addresses, outside⟩,
    check_sound apart answers (fun a _ out _ => outside a out) h⟩

end Matchmark.Prove.VariableCheck
