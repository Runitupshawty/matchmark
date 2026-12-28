/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Place

/-!
# Numbers and their bytes

Where code loads or stores less than a word, each byte of memory has a row of its own. A load of several bytes
needs a row for the number that they are together, and a store needs a row for each byte of a number.

Two things keep the clauses few. The bytes of a number that was put together from bytes are these bytes. And
a number put together has a total like every sum: the first byte, and 256 times the next one, and so on. So
whoever puts the same bytes together once more finds the same row.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- `go xs`, with the numbers worked out first, for the same reason as `ready`. -/
def readyList {α : Type} : List Nat → (List Nat → α) → α
  | [], go => go []
  | x :: xs, go => ready x fun x => readyList xs fun xs => go (x :: xs)

theorem readyList_eq {α : Type} (xs : List Nat) (go : List Nat → α) : readyList xs go = go xs := by
  induction xs generalizing go with
  | nil => rfl
  | cons x xs ih => rw [readyList, ready_eq, ih]

/-- The total of the number that has its bytes in these rows, the lowest one first. -/
def Total.joined (sums : Index Summed) : List Nat → Option Nat
  | [] => some 0
  | x :: xs => (ofRow sums x).bind fun t => (joined sums xs).map fun u => more t 256 u

/-- The bits of row `z` from `bit` on are those of the bytes in these rows. -/
def joinFamilies (z : Nat) : (bit : Nat) → List Nat → List Family
  | _, [] => []
  | bit, x :: xs => sameBits x 0 z bit 8 ++ joinFamilies z (bit + 8) xs

/-- Adds that these rows hold the bytes of row `z` from byte `k` on. -/
def byteFacts (z : Nat) : (k : Nat) → List Nat → Index Fact → Index Fact
  | _, [], facts => facts
  | k, x :: xs, facts => byteFacts z (k + 1) xs (facts.add (.byte z k x) (z + k))

/-- A row that holds the number with its bytes in these rows, the lowest one first. -/
def Paths.join (s : Paths) (xs : List Nat) : Nat × Paths :=
  match xs with
  | [x] => (x, s)
  | xs =>
    let total := Total.joined s.sums xs
    match total.bind (Total.find s.sums) with
    | some z => (z, s)
    | none =>
      (s.next, { s with
        next := s.next + 1
        families := joinFamilies s.next 0 xs ++ s.families
        known := .within s.next (.ofNat 32 (2 ^ (8 * xs.length) - 1)) :: s.known
        sums := match total with
          | some t => Total.learn s.sums s.next t
          | none => s.sums
        facts := byteFacts s.next 0 xs s.facts })

/-- A row that holds this number. -/
def Paths.number (s : Paths) (v : Word) : Nat × Paths :=
  match Total.find s.sums v.toNat with
  | some z => (z, s)
  | none =>
    (s.next, { s with
      next := s.next + 1
      known := .value s.next v :: s.known
      sums := Total.learn s.sums s.next v.toNat })

/-- A row that holds byte `k` of row `x`. -/
def Paths.byte (s : Paths) (x k : Nat) : Nat × Paths :=
  let found := (s.facts.get (x + k)).findSome? fun
    | .byte x' k' z => if x' = x ∧ k' = k then some z else none
    | _ => none
  match found with
  | some z => (z, s)
  | none =>
    match (Total.ofRow s.sums x).bind Total.number with
    | some v => s.number (byteOf v k)
    | none =>
      (s.next, { s with
        next := s.next + 1
        families := sameBits x (8 * k) s.next 0 8 ++ s.families
        known := .within s.next 255#32 :: s.known
        facts := (s.facts.add (.byte x k s.next) (x + k)).add (.byte s.next 0 s.next) s.next })

/-- Rows that hold `n` bytes of row `x`, from byte `k` on. -/
def Paths.bytes (s : Paths) (x k : Nat) : (n : Nat) → List Nat × Paths
  | 0 => ([], s)
  | n + 1 =>
    let (z, s) := s.byte x k
    let (zs, s) := s.bytes x (k + 1) n
    (ready z fun z => z :: zs, s)

/--
Whoever puts these four bytes of row `x` together gets row `x`, if there is no row for that so far. The total of
row `x` stays what it is.
-/
def Paths.remember (s : Paths) (x : Nat) (zs : List Nat) : Paths :=
  match Total.joined s.sums zs, Total.ofRow s.sums x with
  | some t, some old =>
    match Total.find s.sums t with
    | some _ => s
    | none => { s with sums := (s.sums.add ⟨x, t⟩ (Total.key t)).add ⟨x, old⟩ x }
  | _, _ => s

/-! ## What these rows hold -/

/-- Shifting to the left and back keeps the lowest bits, and fills the others with the highest of them. -/
theorem shift_back (v : Word) {n keep : Nat} (all : keep + n = 32) (some' : 0 < keep) :
    (v <<< n).sshiftRight n = (v.extractLsb' 0 keep).signExtend 32 := by
  have bit (i : Nat) (hi : i < keep) : (v <<< n).getLsbD (n + i) = (v.extractLsb' 0 keep).getLsbD i := by
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', decide_eq_true hi, Nat.zero_add,
      decide_eq_true (all ▸ Nat.add_comm n i ▸ Nat.add_lt_add_right hi n),
      decide_eq_false (Nat.not_lt.2 (Nat.le_add_right n i)), Nat.add_sub_cancel_left]
    rfl
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, decide_eq_false (Nat.not_le.2 hi), decide_eq_true hi]
  by_cases low : i < keep
  · rw [ite_eq_left low, ite_eq_left (all ▸ Nat.add_comm n i ▸ Nat.add_lt_add_right low n), bit i low]
    rfl
  · have all' : 32 = n + keep := all.symm.trans (Nat.add_comm ..)
    have last : 32 - 1 = n + (keep - 1) := (congrArg (· - 1) all').trans (Nat.add_sub_assoc some' n)
    have high : ¬ n + i < 32 := Nat.not_lt.2 (all' ▸ Nat.add_le_add_left (Nat.not_lt.1 low) n)
    rw [ite_eq_right low, ite_eq_right high, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, last,
      bit _ (Nat.sub_lt some' Nat.one_pos)]
    rfl

/-- What `lb` makes of a number. -/
theorem signed_byte (v : Word) : Op.eval .sra (Op.eval .sll v 24#32) 24#32 = Load.extend .byte v :=
  shift_back v (n := 24) (keep := 8) rfl (by decide)

/-- What `lh` makes of a number. -/
theorem signed_half (v : Word) : Op.eval .sra (Op.eval .sll v 16#32) 16#32 = Load.extend .half v :=
  shift_back v (n := 16) (keep := 16) rfl (by decide)

/-- The bytes from `a` on are in these rows. -/
def HoldBytes (vs : List Word) (xs : List Nat) (m : Mem) (a : Word) : Prop :=
  ∀ k x, xs[k]? = some x → Puts vs x ((m (a + .ofNat 32 k)).setWidth 32)

theorem Total.joined_holds {sums : Index Summed} {rows : Nat → Word} (h : ∀ s ∈ sums, s.Holds rows) {m : Mem}
    {a : Word} {xs : List Nat} {t : Nat} (ht : joined sums xs = some t)
    (hx : ∀ k x, xs[k]? = some x → rows x = (m (a + .ofNat 32 k)).setWidth 32) :
    value rows t = readMem m a xs.length := by
  induction xs generalizing a t with
  | nil => cases ht; exact value_zero
  | cons x xs ih =>
    obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ht
    have rest := ih hw fun k y hy => (hx (k + 1) y hy).trans (by rw [add_next a k])
    have first := hx 0 x rfl
    rw [BitVec.add_zero] at first
    rw [value_more _ (by decide), ← ofRow_holds h hu, first, rest]
    exact (read_succ ..).symm

theorem joinFamilies_hold {rows : Nat → Word} {z bit : Nat} {xs : List Nat} (fits : bit + 8 * xs.length ≤ 32)
    (h : ∀ k x, xs[k]? = some x → ∀ i < 8, (rows z).getLsbD (bit + 8 * k + i) = (rows x).getLsbD i) :
    ∀ f ∈ joinFamilies z bit xs, f.Holds rows := by
  induction xs generalizing bit with
  | nil => exact fun _ hf => nomatch hf
  | cons x xs ih =>
    have more : bit + 8 + 8 * xs.length ≤ 32 := by
      rwa [List.length_cons, Nat.mul_succ, Nat.add_comm (8 * _), ← Nat.add_assoc] at fits
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · refine sameBits_hold (by decide) (Nat.le_of_add_right_le more) (fun i hi => ?_) f hf
      rw [Nat.zero_add]
      exact h 0 x rfl i hi
    · refine ih more (fun k y hy i hi => ?_) f hf
      rw [Nat.add_assoc bit, Nat.add_comm 8, ← Nat.mul_succ]
      exact h (k + 1) y hy i hi

theorem mem_byteFacts {z k : Nat} {xs : List Nat} {facts : Index Fact} {d : Fact}
    (h : d ∈ byteFacts z k xs facts) : (∃ j x, xs[j]? = some x ∧ d = .byte z (k + j) x) ∨ d ∈ facts := by
  induction xs generalizing k facts with
  | nil => exact .inr h
  | cons x xs ih =>
    rcases ih h with ⟨j, y, hy, rfl⟩ | h
    · exact .inl ⟨j + 1, y, hy, by rw [Nat.add_assoc, Nat.add_comm 1]⟩
    · exact (Index.mem_add h).imp (fun e => ⟨0, x, rfl, e⟩) id

variable {s : Paths} {vs : List Word} {course : Course}

theorem Paths.join_holds {xs : List Nat} {m : Mem} {a : Word} (sound : s.Sound vs course)
    (few : xs.length ≤ 4) (hx : HoldBytes vs xs m a) :
    ∃ vs', vs <+: vs' ∧ (s.join xs).2.Sound vs' course ∧ (s.join xs).2.places = s.places ∧
      Puts vs' (s.join xs).1 (readMem m a xs.length) := by
  unfold Paths.join
  split
  · rename_i x
    refine ⟨vs, List.prefix_rfl, sound, rfl, fun rows hr => (hx 0 x rfl rows hr).trans ?_⟩
    rw [BitVec.add_zero]
    exact (read_one ..).symm
  · dsimp only
    split
    · rename_i z found
      obtain ⟨t, ht, hz⟩ := Option.bind_eq_some_iff.1 found
      exact ⟨vs, List.prefix_rfl, sound, rfl, fun rows hr => (Total.find_holds (sound.sums rows hr) hz).trans
        (Total.joined_holds (sound.sums rows hr) ht fun k x h => hx k x h rows hr)⟩
    · let more : List Word := [readMem m a xs.length]
      have le : vs <+: vs ++ more := List.prefix_append ..
      have hz : Puts (vs ++ more) s.next (readMem m a xs.length) := fun rows hr => by
        rw [sound.next]
        exact hr.behind (j := 0) (by simp [more])
      refine ⟨_, le, sound.more (more := more) (ks := [_]) (fun rows hr => ?_) (fun rows hr k hk => ?_)
        (fun rows hr => ?_) fun d hd => ?_, rfl, hz⟩
      · refine joinFamilies_hold (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left 8 few) fun k x h i hi => ?_
        have hk : k < xs.length := (List.getElem?_eq_some_iff.1 h).1
        rw [hz rows hr, Nat.zero_add, read_byte m a few hk hi, (hx k x h).mono le rows hr, BitVec.getLsbD_setWidth,
          decide_eq_true (Nat.lt_trans hi (by decide)), Bool.true_and]
      · cases List.mem_singleton.1 hk
        refine Known.within_holds fun i hi => ?_
        rw [hz rows hr] at hi
        have small : i < 8 * xs.length := Nat.lt_of_not_le fun h => by
          rw [read_high m a h] at hi
          cases hi
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, decide_eq_true small,
          decide_eq_true (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 8 few)), Bool.and_self]
      · have old := sound.sums rows (hr.of_prefix le)
        split
        · rename_i t ht
          exact Total.learn_holds old ((hz rows hr).trans
            (Total.joined_holds old ht fun k x h => (hx k x h).mono le rows hr).symm)
        · exact old
      · refine (mem_byteFacts hd).imp_left ?_
        rintro ⟨k, x, h, rfl⟩
        have hk : k < xs.length := (List.getElem?_eq_some_iff.1 h).1
        rw [Nat.zero_add]
        exact ⟨_, hz, byteOf_read m a few hk ▸ (hx k x h).mono le⟩

theorem Paths.number_holds (sound : s.Sound vs course) (v : Word) :
    ∃ vs', vs <+: vs' ∧ (s.number v).2.Sound vs' course ∧ (s.number v).2.places = s.places ∧
      Puts vs' (s.number v).1 v := by
  unfold Paths.number
  split
  · rename_i z found
    exact ⟨vs, List.prefix_rfl, sound, rfl, fun rows hr =>
      (Total.find_holds (sound.sums rows hr) found).trans (Total.value_toNat v)⟩
  · have le : vs <+: vs ++ [v] := List.prefix_append ..
    have hz : Puts (vs ++ [v]) s.next v := fun rows hr => by
      rw [sound.next]
      exact hr.behind (j := 0) (by simp)
    refine ⟨_, le, sound.more (more := [v]) (fs := []) (ks := [_]) (fun _ _ _ h => nomatch h)
      (fun rows hr k hk => ?_) (fun rows hr => ?_) (fun d hd => .inr hd), rfl, hz⟩
    · cases List.mem_singleton.1 hk
      exact Known.value_holds (hz rows hr)
    · exact Total.learn_holds (sound.sums rows (hr.of_prefix le))
        ((hz rows hr).trans (Total.value_toNat v).symm)

theorem Paths.byte_holds {x k : Nat} {v : Word} (sound : s.Sound vs course) (hk : k < 4) (hx : Puts vs x v) :
    ∃ vs', vs <+: vs' ∧ (s.byte x k).2.Sound vs' course ∧ (s.byte x k).2.places = s.places ∧
      Puts vs' (s.byte x k).1 (byteOf v k) := by
  unfold Paths.byte
  dsimp only
  split
  · rename_i z found
    refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    obtain ⟨d, hd, hf⟩ := List.exists_of_findSome?_eq_some found
    split at hf
    · split at hf
      · rename_i same
        cases hf
        obtain ⟨w, hw, hz⟩ := sound.facts _ (Index.mem_of_mem_get hd)
        obtain ⟨rfl, rfl⟩ := same
        rwa [hx.unique hw]
      · cases hf
    · cases hf
  · split
    · rename_i w hw
      obtain ⟨t, ht, hw⟩ := Option.bind_eq_some_iff.1 hw
      have hr := starts_getD vs
      have same : v = w := (hx _ hr).symm.trans
        ((Total.ofRow_holds (sound.sums _ hr) ht).trans (Total.number_holds hw))
      rw [same]
      exact number_holds sound (byteOf w k)
    · let more : List Word := [byteOf v k]
      have le : vs <+: vs ++ more := List.prefix_append ..
      have hz : Puts (vs ++ more) s.next (byteOf v k) := fun rows hr => by
        rw [sound.next]
        exact hr.behind (j := 0) (by simp [more])
      have inside : 8 * k + 8 ≤ 32 := Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 hk
      refine ⟨_, le, sound.more (more := more) (ks := [_]) (fun rows hr => ?_) (fun rows hr f hf => ?_)
        (fun rows hr => sound.sums rows (hr.of_prefix le)) fun d hd => ?_, rfl, hz⟩
      · refine sameBits_hold inside (by decide) fun i hi => ?_
        rw [hz rows hr, hx.mono le rows hr, Nat.zero_add, byteOf_bit, decide_eq_true hi, Bool.and_true]
      · cases List.mem_singleton.1 hf
        refine Known.within_holds fun i hi => ?_
        rw [hz rows hr] at hi
        exact (Bool.and_eq_true_iff.1 ((BitVec.getLsbD_and ..).symm.trans hi)).2
      · rcases Index.mem_add hd with rfl | hd
        · exact .inl ⟨_, hz, (byteOf_byte v k).symm ▸ hz⟩
        · refine (Index.mem_add hd).imp_left ?_
          rintro rfl
          exact ⟨v, hx.mono le, hz⟩

theorem Paths.bytes_holds {x k n : Nat} {v : Word} (sound : s.Sound vs course) (few : k + n ≤ 4)
    (hx : Puts vs x v) :
    ∃ vs', vs <+: vs' ∧ (s.bytes x k n).2.Sound vs' course ∧ (s.bytes x k n).2.places = s.places ∧
      (s.bytes x k n).1.length = n ∧
      ∀ j z, (s.bytes x k n).1[j]? = some z → Puts vs' z (byteOf v (k + j)) := by
  induction n generalizing s vs k with
  | zero => exact ⟨vs, List.prefix_rfl, sound, rfl, rfl, fun _ _ h => nomatch h⟩
  | succ n ih =>
    have hk : k < 4 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) few
    obtain ⟨vs1, le1, sound1, same1, first⟩ := byte_holds sound hk hx
    obtain ⟨vs2, le2, sound2, same2, long, rest⟩ :=
      ih sound1 (k := k + 1) (by rwa [Nat.add_assoc, Nat.add_comm 1]) (hx.mono le1)
    simp only [Paths.bytes, ready_eq]
    refine ⟨vs2, le1.trans le2, sound2, same2.trans same1, congrArg (· + 1) long, fun j z hz => ?_⟩
    cases j with
    | zero => cases hz; exact first.mono le2
    | succ j =>
      rw [Nat.add_comm j, ← Nat.add_assoc]
      exact rest j z hz

theorem Paths.remember_holds {x : Nat} {v : Word} {zs : List Nat} (sound : s.Sound vs course)
    (four : zs.length = 4) (hx : Puts vs x v) (hz : ∀ j z, zs[j]? = some z → Puts vs z (byteOf v j)) :
    (s.remember x zs).Sound vs course ∧ (s.remember x zs).places = s.places := by
  unfold Paths.remember
  split
  · rename_i t old ht hold
    split
    · exact ⟨sound, rfl⟩
    · refine ⟨⟨sound.next, sound.families, sound.known, sound.results, fun rows hr => ?_, sound.facts,
        sound.places⟩, rfl⟩
      have sums := sound.sums rows hr
      have total : rows x = Total.value rows t := by
        rw [Total.joined_holds (m := writeMem (fun _ => 0#8) 0#32 v 4) (a := 0#32) sums ht fun k z h =>
          (hz k z h rows hr).trans (write_byte _ _ _ (Nat.le_refl 4) (four ▸ (List.getElem?_eq_some_iff.1 h).1)).symm,
          four, read_write_four]
        exact hx rows hr
      intro o ho
      rcases Index.mem_add ho with rfl | ho
      · exact Total.ofRow_holds sums hold
      · rcases Index.mem_add ho with rfl | ho
        · exact total
        · exact sums o ho
  · exact ⟨sound, rfl⟩

end Matchmark.Prove.Sat
