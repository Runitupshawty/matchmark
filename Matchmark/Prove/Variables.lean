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
* `Claim.Apart.shape_of_parts`: the same for parts that begin at the same address on both sides and lie in no
  variable.
* `SameMemory.read` and `SameMemory.write`: a word of a variable is the same on both sides, and stays so when both
  sides write the same number to it.
-/

namespace Matchmark.Variables

open RV32 Prove

/-- Two addresses of the same byte are near: `Different` asks for more than `Equivalent` excludes. -/
theorem SameAddress.near {V : List Variable} {a b : Word} (h : SameAddress V a b) : Near V a b := by
  cases h with
  | «variable» hx hn => exact .inr ⟨_, hx, _, Nat.le_of_lt hn, rfl, rfl⟩
  | outside => exact .inl rfl

/-- The first bytes of a variable on the two sides -/
theorem SameAddress.base {V : List Variable} {x : Variable} (hx : x ∈ V) (size : 0 < x.size) :
    SameAddress V x.left x.right := by
  simpa using SameAddress.variable hx size

theorem sameValue_address {V : List Variable} {v w : Word} (h : SameAddress V v w) : SameValue V true v w := by
  simpa [SameValue] using h

theorem SameValue.address {V : List Variable} {v w : Word} (h : SameValue V true v w) : SameAddress V v w := by
  simpa [SameValue] using h

theorem sameValue_number {V : List Variable} {v : Word} : SameValue V false v v := by
  simp [SameValue]

/-- Without words that hold an address, no byte is in one. -/
theorem not_inWord {V : List Variable} (noWords : ∀ y ∈ V, y.words = []) (a : Word) : ¬ InWord V a := by
  rintro ⟨y, hy, o, ho, _⟩
  rw [noWords y hy] at ho
  cases ho

theorem otherValue_number {V : List Variable} {v w : Word} (h : v ≠ w) : OtherValue V false v w := by
  simpa [OtherValue] using h

theorem otherValue_address {V : List Variable} {v w : Word} (h : ¬ Near V v w) : OtherValue V true v w := by
  simpa [OtherValue] using h

/-- A value that is the same is no other value. -/
theorem SameValue.not_other {V : List Variable} {address : Bool} {v w : Word} (h : SameValue V address v w) :
    ¬ OtherValue V address v w := by
  unfold SameValue at h
  unfold OtherValue
  cases address
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact fun d => d h
  · simp only [↓reduceIte] at h ⊢
    exact fun d => d h.near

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
      ∀ y ∈ c.variables, y ≠ x →
        (x.left.toNat + x.size ≤ y.left.toNat ∨ y.left.toNat + y.size ≤ x.left.toNat) ∧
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
    ∀ a b a' b', Partners c.variables [] S T r q a b → Partners c.variables [] S T r q a' b' →
      (a = a' ↔ b = b') := by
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

/--
Parts that begin at the same address on both sides and lie in no variable keep the shape, too: each byte has one
partner on the other side.
-/
theorem Claim.Apart.shape_of_parts {c : Claim} {S T : Calls.Stack} {r q : Regs} {memory : List Calls.Memory}
    (h : c.Apart S T) (parts : ∀ p ∈ memory, (p.region r).base = (p.region q).base ∧
      ∀ n < p.size, Elsewhere c.variables ((p.region r).base + .ofNat 32 n)) :
    ∀ a b a' b', Partners c.variables memory S T r q a b → Partners c.variables memory S T r q a' b' →
      (a = a' ↔ b = b') := by
  have twin : ∀ a b, Partners c.variables memory S T r q a b →
      (a = b ∧ Elsewhere c.variables a) ∨ ∃ x ∈ c.variables, ∃ n < x.size, a = x.left + .ofNat 32 n ∧
        b = x.right + .ofNat 32 n := by
    intro a b hab
    cases hab with
    | @part p hp n hn =>
      obtain ⟨base, out⟩ := parts p hp
      exact .inl ⟨by rw [base], out n hn⟩
    | @«variable» x hx _ n hn => exact .inr ⟨x, hx, n, hn, rfl, rfl⟩
    | outside out => exact .inl ⟨rfl, out.2.2⟩
  intro a b a' b' hab hab'
  rcases twin a b hab with ⟨rfl, out⟩ | ⟨x, hx, n, hn, rfl, rfl⟩ <;>
    rcases twin a' b' hab' with ⟨rfl, out'⟩ | ⟨y, hy, k, hk, rfl, rfl⟩
  · exact Iff.rfl
  · constructor <;> intro e
    · exact absurd (e ▸ Calls.has_byte (g := y.leftBytes) hk) (out y hy).1
    · exact absurd (e ▸ Calls.has_byte (g := y.rightBytes) hk) (out y hy).2
  · constructor <;> intro e
    · exact absurd (e ▸ Calls.has_byte (g := x.leftBytes) hn) (out' x hx).1
    · exact absurd (e ▸ Calls.has_byte (g := x.rightBytes) hn) (out' x hx).2
  · by_cases same : y = x
    · subst same
      constructor <;> intro e <;> bv_omega
    · have left := (h y hy _).1 (Calls.has_byte (g := y.leftBytes) hk)
      have right := (h y hy _).2 (Calls.has_byte (g := y.rightBytes) hk)
      constructor <;> intro e
      · exact absurd (left.2 x hx (e ▸ Calls.has_byte (g := x.leftBytes) hn)) (Ne.symm same)
      · exact absurd (right.2 x hx (e ▸ Calls.has_byte (g := x.rightBytes) hn)) (Ne.symm same)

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
      rcases differ with h | ⟨i, hi, gp, h⟩ | ⟨x, y, hxy, word, h, _⟩ | ⟨x, hx, o, ho, _, h⟩
      · exact h (backLeft.trans (start.back ▸ backRight.symm))
      · by_cases result : i ∈ c.function.results
        · exact (answers.results i result).not_other h
        · have stays := hi.resolve_right result
          have left := answers.left.registers i stays result
          have right := answers.right.registers i stays result
          refine (?_ : SameValue c.variables (c.function.addressAtReturn i) _ _).not_other h
          unfold SameValue Function.addressAtReturn
          rw [left, right]
          simp only [result, ↓reduceIte, decide_eq_true_eq]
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
      rcases differ with ⟨i, hi, h⟩ | ⟨p, hp, use, n, hn, word, h, _⟩
      · exact (alike.registers i (.inl hi)).not_other h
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
