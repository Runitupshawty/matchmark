/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Variables
import Matchmark.Prove.Calls

/-!
# Facts about the definitions for code whose variables moved

* `Claim.not_different_of_equivalent`: no claim of `Matchmark/Trusted/Variables.lean` can get both verdicts.
* `SameAddress.near`: the address of the same byte on both sides is also `Near`.
* `Claim.apart_of_bounds`, `Claim.Apart.shape`: when variables lie apart, and that the bytes of a function without
  parts then have one partner each.
* `SameMemory.read` and `SameMemory.write`: a word of a variable is the same on both sides, and stays so when both
  sides write the same number to it.
-/

namespace Matchmark.Variables

open RV32 Prove

/-- Two addresses of the same byte are near: `Different` asks for more than `Equivalent` excludes. -/
theorem SameAddress.near {V : List Variable} {S T : Calls.Stack} {a b : Word} (h : SameAddress V S T a b) :
    Near V a b := by
  cases h with
  | «variable» hx hn => exact .inr ⟨_, hx, _, Nat.le_of_lt hn, rfl, rfl⟩
  | outside => exact .inl rfl

/-- The first bytes of a variable on the two sides -/
theorem SameAddress.base {V : List Variable} {S T : Calls.Stack} {x : Variable} (hx : x ∈ V) (size : 0 < x.size) :
    SameAddress V S T x.left x.right := by
  simpa using SameAddress.variable (S := S) (T := T) hx size

theorem Function.sameValue_address {f : Function} {V : List Variable} {S T : Calls.Stack} {i : Reg} {v w : Word}
    (address : i ∈ f.addresses) (h : SameAddress V S T v w) : f.SameValue V S T i v w := by
  simpa [Function.SameValue, address] using h

theorem Function.SameValue.address {f : Function} {V : List Variable} {S T : Calls.Stack} {i : Reg} {v w : Word}
    (h : f.SameValue V S T i v w) (address : i ∈ f.addresses) : SameAddress V S T v w := by
  simpa [Function.SameValue, address] using h

/-- Without words that hold an address, no byte is in one. -/
theorem not_inWord {V : List Variable} (noWords : ∀ y ∈ V, y.words = []) (a : Word) : ¬ InWord V a := by
  rintro ⟨y, hy, o, ho, _⟩
  rw [noWords y hy] at ho
  cases ho

theorem Function.differ_number {f : Function} {V : List Variable} {i : Reg} {v w : Word} (number : i ∉ f.addresses)
    (h : v ≠ w) : f.Differ V i v w := by
  simpa [Function.Differ, number] using h

theorem Function.differ_address {f : Function} {V : List Variable} {i : Reg} {v w : Word} (address : i ∈ f.addresses)
    (h : ¬ Near V v w) : f.Differ V i v w := by
  simpa [Function.Differ, address] using h

theorem Function.SameValue.not_differ {f : Function} {V : List Variable} {S T : Calls.Stack} {i : Reg} {v w : Word}
    (h : f.SameValue V S T i v w) : ¬ f.Differ V i v w := by
  unfold Function.SameValue at h
  unfold Function.Differ
  by_cases hi : i ∈ f.addresses
  · simp only [hi, ↓reduceIte] at h ⊢
    exact fun d => d h.near
  · simp only [hi, ↓reduceIte] at h ⊢
    exact fun d => d h

/-! ## Places -/

theorem add_ofNat_add (a : Word) (o k : Nat) : a + BitVec.ofNat 32 o + BitVec.ofNat 32 k = a + .ofNat 32 (o + k) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- A part of memory that does not wrap around has the addresses from its base up to its end. -/
theorem has_bounds {g : Region} {a : Word} (h : g.Has a 1) (fits : g.base.toNat + g.size ≤ 2 ^ 32) :
    g.base.toNat ≤ a.toNat ∧ a.toNat < g.base.toNat + g.size := by
  unfold Region.Has at h
  rw [BitVec.toNat_sub] at h
  have := a.isLt
  have := g.base.isLt
  omega

/-- What `Claim.Apart` asks, in numbers that can be checked when the variables and the stacks are known. -/
theorem Claim.apart_of_bounds {c : Claim} {S T : Calls.Stack}
    (h : ∀ x ∈ c.variables, x.left.toNat + x.size ≤ 2 ^ 32 ∧ x.right.toNat + x.size ≤ 2 ^ 32 ∧
      (x.left.toNat + x.size ≤ S.low ∨ S.high ≤ x.left.toNat) ∧
      (x.right.toNat + x.size ≤ T.low ∨ T.high ≤ x.right.toNat) ∧
      ∀ y ∈ c.variables, y ≠ x → (x.left.toNat + x.size ≤ y.left.toNat ∨ y.left.toNat + y.size ≤ x.left.toNat) ∧
        (x.right.toNat + x.size ≤ y.right.toNat ∨ y.right.toNat + y.size ≤ x.right.toNat)) : c.Apart S T := by
  intro x hx a
  obtain ⟨fitsLeft, fitsRight, stackLeft, stackRight, others⟩ := h x hx
  refine ⟨fun has => ⟨?_, fun y hy has' => ?_⟩, fun has => ⟨?_, fun y hy has' => ?_⟩⟩
  · have := has_bounds has fitsLeft
    unfold Calls.Stack.Has
    exact fun _ => by simp only [Variable.leftBytes] at this; omega
  · refine Classical.byContradiction fun ne => ?_
    have := has_bounds has fitsLeft
    have := has_bounds has' (h y hy).1
    have := (others y hy ne).1
    simp only [Variable.leftBytes] at *
    omega
  · have := has_bounds has fitsRight
    unfold Calls.Stack.Has
    exact fun _ => by simp only [Variable.rightBytes] at this; omega
  · refine Classical.byContradiction fun ne => ?_
    have := has_bounds has fitsRight
    have := has_bounds has' (h y hy).2.1
    have := (others y hy ne).2
    simp only [Variable.rightBytes] at *
    omega

theorem Claim.Apart.not_left {c : Claim} {S T : Calls.Stack} (h : c.Apart S T) {x : Variable}
    (hx : x ∈ c.variables) {n : Nat} (hn : n < x.size) : ¬ S.Has (x.left + .ofNat 32 n) :=
  ((h x hx _).1 (Calls.has_byte (g := x.leftBytes) hn)).1

theorem Claim.Apart.not_right {c : Claim} {S T : Calls.Stack} (h : c.Apart S T) {x : Variable}
    (hx : x ∈ c.variables) {n : Nat} (hn : n < x.size) : ¬ T.Has (x.right + .ofNat 32 n) :=
  ((h x hx _).2 (Calls.has_byte (g := x.rightBytes) hn)).1

/-- Without parts, a byte has one partner on the other side, if the variables lie apart. -/
theorem Claim.Apart.shape {c : Claim} {S T : Calls.Stack} {r q : Regs} (h : c.Apart S T) :
    ∀ a b a' b', Partners c.variables [] S T r q a b → Partners c.variables [] S T r q a' b' → (a = a' ↔ b = b') := by
  intro a b a' b' hab hab'
  cases hab with
  | part hp => cases hp
  | @«variable» x hx _ n hn =>
    cases hab' with
    | part hp => cases hp
    | @«variable» y hy _ k hk =>
      by_cases same : y = x
      · subst same
        constructor <;> intro e <;> bv_omega
      · have left := (h y hy _).1 (Calls.has_byte (g := y.leftBytes) hk)
        have right := (h y hy _).2 (Calls.has_byte (g := y.rightBytes) hk)
        constructor <;> intro e
        · exact absurd (left.2 x hx (e ▸ Calls.has_byte (g := x.leftBytes) hn)) (Ne.symm same)
        · exact absurd (right.2 x hx (e ▸ Calls.has_byte (g := x.rightBytes) hn)) (Ne.symm same)
    | outside out =>
      constructor <;> intro e
      · exact absurd (e ▸ Calls.has_byte (g := x.leftBytes) hn) (out.2.2 x hx).1
      · exact absurd (e ▸ Calls.has_byte (g := x.rightBytes) hn) (out.2.2 x hx).2
  | outside out =>
    cases hab' with
    | part hp => cases hp
    | @«variable» y hy _ k hk =>
      constructor <;> intro e
      · exact absurd (e ▸ Calls.has_byte (g := y.leftBytes) hk) (out.2.2 y hy).1
      · exact absurd (e ▸ Calls.has_byte (g := y.rightBytes) hk) (out.2.2 y hy).2
    | outside => exact Iff.rfl

/-! ## Memory -/

/-- What is read depends on nothing but the bytes there, wherever they are. -/
theorem read_moved {m m' : Mem} {a b : Word} {n : Nat}
    (h : ∀ k < n, m (a + BitVec.ofNat 32 k) = m' (b + BitVec.ofNat 32 k)) : readMem m a n = readMem m' b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have first : m a = m' b := by simpa using h 0 (Nat.zero_lt_succ n)
    have rest : readMem m (a + 1#32) n = readMem m' (b + 1#32) n := by
      refine ih fun k hk => ?_
      have := h (k + 1) (Nat.succ_lt_succ hk)
      rwa [add_next a k, add_next b k] at this
    simp only [readMem, first, rest]

/-- A byte that was written holds the same on both sides, wherever it is. -/
theorem write_moved (m m' : Mem) (a b v : Word) {n k : Nat} (hn : n ≤ 4) (hk : k < n) :
    writeMem m a v n (a + .ofNat 32 k) = writeMem m' b v n (b + .ofNat 32 k) := by
  induction n generalizing a b v k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [writeMem]
    | succ k =>
      have far (x : Word) : x + BitVec.ofNat 32 (k + 1) ≠ x := by
        intro e
        have zero : BitVec.ofNat 32 (k + 1) = 0#32 := by bv_omega
        have := congrArg BitVec.toNat zero
        simp at this
        omega
      simp only [writeMem, far, ↓reduceIte]
      rw [add_next a k, add_next b k]
      exact ih _ _ _ (by omega) (by omega)

/-- A word of a variable is the same on both sides, if no variable holds an address. -/
theorem SameMemory.read {V : List Variable} {memory : List Calls.Memory} {S T : Calls.Stack} {r q : Regs}
    {m n : Mem} (h : SameMemory V memory S T r q m n) (noWords : ∀ y ∈ V, y.words = []) {x : Variable}
    (hx : x ∈ V) (data : x.kind ≠ .code) {o : Nat} (ho : o + 4 ≤ x.size) :
    readMem m (x.left + .ofNat 32 o) 4 = readMem n (x.right + .ofNat 32 o) 4 := by
  refine read_moved fun k hk => ?_
  rw [add_ofNat_add, add_ofNat_add]
  refine h.bytes _ _ (.variable hx data (by omega)) ?_
  rintro ⟨y, hy, o', ho', _⟩
  rw [noWords y hy] at ho'
  cases ho'

/-- Both sides write the same number to the same word of a variable, and memory stays the same. -/
theorem SameMemory.write {V : List Variable} {memory : List Calls.Memory} {S T : Calls.Stack} {r q : Regs}
    {m n : Mem} (h : SameMemory V memory S T r q m n) (noWords : ∀ y ∈ V, y.words = [])
    (shape : ∀ a b a' b', Partners V memory S T r q a b → Partners V memory S T r q a' b' → (a = a' ↔ b = b'))
    {x : Variable} (hx : x ∈ V) (data : x.kind ≠ .code) {o : Nat} (ho : o + 4 ≤ x.size) (v : Word) :
    SameMemory V memory S T r q (writeMem m (x.left + .ofNat 32 o) v 4) (writeMem n (x.right + .ofNat 32 o) v 4) := by
  refine ⟨fun a b hab word => ?_, fun y hy o' ho' => by rw [noWords y hy] at ho'; cases ho'⟩
  by_cases written : ∃ k < 4, a = x.left + .ofNat 32 o + .ofNat 32 k
  · obtain ⟨k, hk, rfl⟩ := written
    have partner : Partners V memory S T r q (x.left + .ofNat 32 (o + k)) (x.right + .ofNat 32 (o + k)) :=
      .variable hx data (by omega)
    rw [← add_ofNat_add, ← add_ofNat_add] at partner
    rw [(shape _ _ _ _ hab partner).1 rfl]
    exact write_moved _ _ _ _ _ (Nat.le_refl 4) hk
  · have other : ∀ k < 4, b ≠ x.right + .ofNat 32 o + .ofNat 32 k := by
      intro k hk e
      have partner : Partners V memory S T r q (x.left + .ofNat 32 (o + k)) (x.right + .ofNat 32 (o + k)) :=
        .variable hx data (by omega)
      rw [← add_ofNat_add, ← add_ofNat_add] at partner
      exact written ⟨k, hk, (shape _ _ _ _ hab partner).2 e⟩
    rw [write_other _ _ _ _ _ fun k hk e => written ⟨k, hk, e⟩, write_other _ _ _ _ _ other]
    exact h.bytes a b hab word

/-- The code writes a word of a variable, and the stack stays as it was. -/
theorem Claim.Apart.write_left {c : Claim} {S T : Calls.Stack} (h : c.Apart S T) {x : Variable}
    (hx : x ∈ c.variables) {o : Nat} (ho : o + 4 ≤ x.size) (m : Mem) (v : Word) {a : Word} (inStack : S.Has a) :
    writeMem m (x.left + .ofNat 32 o) v 4 a = m a := by
  refine write_other _ _ _ _ _ fun k hk e => h.not_left hx (n := o + k) (by omega) ?_
  rwa [← add_ofNat_add, ← e]

theorem Claim.Apart.write_right {c : Claim} {S T : Calls.Stack} (h : c.Apart S T) {x : Variable}
    (hx : x ∈ c.variables) {o : Nat} (ho : o + 4 ≤ x.size) (m : Mem) (v : Word) {a : Word} (inStack : T.Has a) :
    writeMem m (x.right + .ofNat 32 o) v 4 a = m a := by
  refine write_other _ _ _ _ _ fun k hk e => h.not_right hx (n := o + k) (by omega) ?_
  rwa [← add_ofNat_add, ← e]

/-- One conditional branch, and then the rest. The registers that it compares hold `v` and `w`. -/
theorem stops_branch {side : Calls.Side} {pc pc' w : Word} {back : List Word} {s : State} {p : Calls.Point}
    {cond : Branch} {a b : Reg} {offset v v' : Word} (fetched : Calls.fetch side.code pc = some (.word w))
    (here : Calls.callOffset (.word w) = none) (decoded : decode w = some (.branch cond a b offset))
    (left : RV32.read s.regs a = v) (right : RV32.read s.regs b = v')
    (there : side.goTo (if cond.eval v v' then pc + offset else pc + 4#32) back s = .at pc' back s)
    (rest : side.Stops (.at pc' back s) p) : side.Stops (.at pc back s) p := by
  refine .next ?_
  rw [← there, ← left, ← right] at rest
  unfold Calls.Side.next
  rw [fetched]
  simpa [here, Encoded.decode, decoded, Encoded.size] using rest

/-- What differs for sure is not the same for all answers. -/
theorem Claim.Differ.not_same {c : Claim} {S : Calls.Stack} {s₀ t₀ : State} {p q : Calls.Point}
    (start : c.Start S s₀ t₀) (h : c.Differ S s₀ t₀ p q) : ¬ c.Same S S s₀ t₀ p q := by
  induction h with
  | exit left right _ _ differ =>
    intro same
    cases same with
    | call left' => cases left.unique left'
    | exit left' right' backLeft backRight answers =>
      cases left.unique left'
      cases right.unique right'
      rcases differ with h | ⟨i, hi, gp, h⟩ | ⟨x, y, hxy, word, h, _⟩ | ⟨x, hx, o, ho, h⟩
      · exact h (backLeft.trans (start.back ▸ backRight.symm))
      · by_cases result : i ∈ c.function.results
        · exact (answers.results i result).not_differ h
        · have stays := hi.resolve_right result
          have left := answers.left.registers i stays result
          have right := answers.right.registers i stays result
          refine (?_ : c.function.SameValue c.variables S S i _ _).not_differ h
          unfold Function.SameValue
          rw [left, right]
          split
          · exact start.addresses i ‹_›
          · by_cases g : i = 3#5
            · have none := gp g
              have equal := start.alike.gp
              unfold Claim.GlobalPointer at equal
              rw [none] at equal
              exact g ▸ equal
            · exact start.registers i g ‹_›
      · exact h (answers.memory.bytes x y hxy word)
      · exact h (answers.memory.words x hx o ho).near
  | event left right _ _ differ =>
    intro same
    cases same with
    | exit left' right' | call left' right' =>
      cases left.unique left'
      cases right.unique right'
      exact differ rfl
  | arguments left right _ _ differ =>
    intro same
    cases same with
    | exit left' => cases left.unique left'
    | call left' right' alike _ =>
      cases left.unique left'
      cases right.unique right'
      rcases differ with ⟨i, hi, h⟩ | ⟨p, hp, use, n, hn, word, h⟩
      · exact (alike.registers i (.inl hi)).not_differ h
      · exact h (alike.memory.bytes _ _ (.part (List.mem_filter.2 ⟨hp, decide_eq_true use⟩) hn) word)
  | later left right _ returns answers _ _ _ ih =>
    intro same
    cases same with
    | exit left' => cases left.unique left'
    | call left' right' _ rest =>
      cases left.unique left'
      cases right.unique right'
      exact ih (rest returns _ _ answers)

/-- No claim can get both verdicts. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨S, s, t, start, differ⟩
  exact differ.not_same start (h.sameResult S S s t start.alike)

end Matchmark.Variables
