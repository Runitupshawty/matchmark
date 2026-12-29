/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.CallDemand

/-!
# Both sides, call by call

`walk` follows both sides of a claim from one call to the next and collects goals: pairs of rows that have to hold the
same. At a call these are the registers that the function can see, at the end what the caller can see. After a call
both sides have one new row for each result. A register that the call may change gets a new row on each side.

All goals go into one problem for the solver. The rows that later calls add say nothing about earlier rows, so what
contradicts a goal that fails also does so without them.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-! ## A call -/

/-- `t`, seen from the other side -/
def Two.swap (t : Two) : Two := ⟨t.other, t.own, t.rows⟩

/-- How far the stack pointer is below its first value. -/
def Half.depth (h : Half) (f : Function) (s : Paths) : Option Nat :=
  (h.key f s 2#5 0#32).bind fun k => ready ((4294967296 - k % 4294967296) % 4294967296) fun d =>
    bif (k / 4294967296).beq 2 && (d % 16).beq 0 && d.ble f.stack then some d else none

/-- The register is in this row from now on. -/
def Half.put (h : Half) (i : Reg) (z : Nat) : Half := { h with row := setRow h.row i z }

/-- Only what is less than `depth` bytes below the first stack pointer stays known. -/
def Half.above (h : Half) (depth : Nat) : Half :=
  { h with cells := h.cells.filter fun c => (4294967296 - depth).ble (c.1 % 4294967296) }

/-- The registers that a call can change, in the order in which they get new rows. -/
def changeable : List Reg :=
  [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5,
    21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

def isIn (i : Reg) (regs : List Reg) : Bool := regs.any fun j => j.toNat.beq i.toNat

/-- New rows for the registers after a call: one for both sides if it is a result, and else one for each side. -/
def Two.renew (results : List Reg) : List Reg → Two → Two
  | [], t => t
  | i :: rest, t =>
    bif isIn i results then
      ready t.rows.next fun z => renew results rest ⟨t.own.put i z, t.other.put i z, { t.rows with next := z + 1 }⟩
    else bif isIn i kept then renew results rest t
    else ready t.rows.next fun z =>
      renew results rest ⟨t.own.put i z, t.other.put i (z + 1), { t.rows with next := z + 2 }⟩

/-- The conditions of a called function on both sides, as goals. -/
def Two.demand (assume : List Cond) (t : Two) : Option (List (Nat × Nat) × Two) :=
  (t.own.demand t.rows assume).bind fun (left, s) => (t.other.demand s assume).map fun (right, s) =>
    (left ++ right, { t with rows := s })

/-- What has to be the same at a call. -/
def Two.asked (g : Function) (t : Two) : List (Nat × Nat) :=
  (g.args ++ g.mayRead ++ [3#5, 4#5]).map fun i => (t.own.row i.toNat, t.other.row i.toNat)

/-- What has to be the same at the end. The rows `z` and `z'` hold the addresses to which the sides return. -/
def Two.returned (f : Function) (t : Two) (z z' : Nat) : List (Nat × Nat) :=
  (z, startRow f t.own.shift 1) :: (z', startRow f t.other.shift 1) ::
    f.results.map (fun i => (t.own.row i.toNat, t.other.row i.toNat)) ++
    (kept.filter fun i => !isIn i f.results).flatMap fun i =>
      [(t.own.row i.toNat, startRow f t.own.shift i.toNat), (t.other.row i.toNat, startRow f t.other.shift i.toNat)]

/-- Puts the pairs of different rows in front of the goals. -/
def withGoals {α : Type} : List (Nat × Nat) → List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], goals, go => go goals
  | (x, y) :: rest, goals, go => ready x fun x => ready y fun y =>
    withGoals rest (bif x.beq y then goals else (x, y) :: goals) go

/-- The two sides at a call of `g`, and behind it. -/
def Two.call (f g : Function) (t : Two) : Option Two :=
  bif g.memory.isEmpty then
    (t.own.depth f t.rows).bind fun d => (t.other.depth f t.rows).bind fun d' =>
      bif (d + g.stack).ble f.stack && (d' + g.stack).ble f.stack then
        some (Two.renew g.results changeable ⟨t.own.above d, t.other.above d', t.rows⟩)
      else none
  else none

/-- Follows both sides for so many calls, with at most `n` instructions of each side between two of them. -/
def walk (c : Calls.Claim) (n : Nat) : Nat → Where → Where → Two → List (Nat × Nat) →
    Option (List (Nat × Nat) × Paths)
  | 0, _, _, _, _ => none
  | events + 1, p, q, t, goals =>
    (t.run c.function c.left (c.calls.map fun f => (f.left, f)) n p).bind fun (p, t) =>
    (t.swap.run c.function c.right (c.calls.map fun f => (f.right, f)) n q).bind fun (q, t) =>
    match p, q with
    | .exit z, .exit z' => some (withGoals (t.swap.returned c.function z z') goals fun goals => (goals, t.rows))
    | .call g back, .call g' back' =>
      if g = g' then
        (t.swap.demand g.assume).bind fun (conditions, t) =>
        (t.call c.function g).bind fun after => withGoals (conditions ++ t.asked g) goals fun goals =>
          bif g.returns then
            (Where.comeBack (c.calls.map fun f => (f.left, f)) t.rows (t.own.row 1) back).bind fun p =>
            (Where.comeBack (c.calls.map fun f => (f.right, f)) t.rows (t.other.row 1) back').bind fun q =>
              walk c n events p q after goals
          else some (goals, t.rows)
      else none
    | _, _ => none

/-! ## What is true of a call -/

variable {f g : Function} {S T : Stack} {s₀ t₀ now wait : RV32.State} {vs vs' : List Word} {t t' : Two}
  {h : Half} {s : Paths} {r r' q q' : Regs} {val val' : Nat → BitVec 8}

theorem isIn_iff {i : Reg} {regs : List Reg} : isIn i regs = true ↔ i ∈ regs := by
  simp only [isIn, List.any_eq_true]
  exact ⟨fun ⟨j, hj, same⟩ => BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true same) ▸ hj,
    fun h => ⟨i, h, Nat.beq_refl _⟩⟩

theorem some_of_bif {α : Type} {b : Bool} {x y : α} (h : (bif b then some x else none) = some y) :
    b = true ∧ x = y := by
  cases b with
  | true => exact ⟨rfl, Option.some.inj h⟩
  | false => cases h

theorem withGoals_eq {α : Type} (new goals : List (Nat × Nat)) (go : List (Nat × Nat) → α) :
    ∃ all, withGoals new goals go = go all ∧ (∀ g ∈ goals, g ∈ all) ∧ ∀ g ∈ new, g.1 = g.2 ∨ g ∈ all := by
  induction new generalizing goals with
  | nil => exact ⟨goals, rfl, fun _ h => h, fun _ h => nomatch h⟩
  | cons g rest ih =>
    obtain ⟨x, y⟩ := g
    rw [withGoals, Sat.ready_eq, Sat.ready_eq]
    obtain ⟨all, eq, old, new⟩ := ih (bif x.beq y then goals else (x, y) :: goals)
    refine ⟨all, eq, fun g hg => old g ?_, fun g hg => ?_⟩
    · cases x.beq y
      · exact .tail _ hg
      · exact hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · cases same : x.beq y with
        | true => exact .inl (Nat.eq_of_beq_eq_true same)
        | false => exact .inr (old _ (by rw [same]; exact .head _))
      · exact new g hg

theorem Half.Holds.put {i : Reg} {z : Nat} {v : Word} (holds : h.Holds vs r val) (hz : Puts vs z v) :
    (h.put i z).Holds vs (write r i v) val :=
  ⟨fun j rows hr => setRow_fits (fun j => holds.reg j rows hr) (hz rows hr) j, holds.cell⟩

theorem Half.Holds.like (holds : h.Holds vs r val) (same : ∀ i, read r i = read r' i) : h.Holds vs r' val :=
  ⟨fun i => same i ▸ holds.reg i, holds.cell⟩

theorem read_write_same (i j : Reg) (same : read r j = read r' j ∨ j = i) :
    read (write r i (read r' i)) j = read r' j := by
  by_cases zero : j = 0#5
  · simp [RV32.read, zero]
  · by_cases ij : j = i
    · subst ij; simp [RV32.read, RV32.write, zero]
    · have := same.resolve_right ij
      simpa [RV32.read, RV32.write, zero, ij] using this

/-- The new rows fit any registers that the call may leave. -/
theorem Two.renew_holds {results regs : List Reg} (sound : t.rows.Sound vs anywhere) (own : t.own.Holds vs r val)
    (other : t.other.Holds vs q val') (left : ∀ i, i ∈ regs ∨ read r i = read r' i)
    (right : ∀ i, i ∈ regs ∨ read q i = read q' i) (same : ∀ i ∈ results, read r' i = read q' i)
    (keptLeft : ∀ i ∈ kept, i ∉ results → read r' i = read r i)
    (keptRight : ∀ i ∈ kept, i ∉ results → read q' i = read q i) :
    ∃ vs', vs <+: vs' ∧ (t.renew results regs).rows.Sound vs' anywhere ∧ (t.renew results regs).own.Holds vs' r' val ∧
      (t.renew results regs).other.Holds vs' q' val' ∧
      (t.renew results regs).own.cells = t.own.cells ∧ (t.renew results regs).other.cells = t.other.cells ∧
      (t.renew results regs).own.shift = t.own.shift ∧ (t.renew results regs).other.shift = t.other.shift := by
  induction regs generalizing t vs r q with
  | nil =>
    exact ⟨vs, List.prefix_rfl, sound, own.like fun i => (left i).resolve_left List.not_mem_nil,
      other.like fun i => (right i).resolve_left List.not_mem_nil, rfl, rfl, rfl, rfl⟩
  | cons i rest ih =>
    have step {r r' : Regs} (h : ∀ j, j ∈ i :: rest ∨ read r j = read r' j) :
        ∀ j, j ∈ rest ∨ read (write r i (read r' i)) j = read r' j := fun j => by
      rcases h j with hj | same
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact .inr (read_write_same _ _ (.inr rfl))
        · exact .inl hj
      · exact .inr (read_write_same _ _ (.inl same))
    have stays {r r' : Regs} (h : ∀ j ∈ kept, j ∉ results → read r' j = read r j) :
        ∀ j ∈ kept, j ∉ results → read r' j = read (write r i (read r' i)) j :=
      fun j hj out => (read_write_same i j (.inl (h j hj out).symm)).symm
    unfold Two.renew
    cases hi : isIn i results with
    | true =>
      rw [Bool.cond_true, Sat.ready_eq]
      obtain ⟨vs1, le1, sound1, hz⟩ := Paths.unknown_holds sound (read r' i)
      have hz' : Puts vs1 t.rows.next (read q' i) := same i (isIn_iff.1 hi) ▸ hz
      obtain ⟨vs', le, rest⟩ := ih (t := ⟨t.own.put i t.rows.next, t.other.put i t.rows.next, _⟩) sound1
        ((own.mono le1).put (i := i) hz) ((other.mono le1).put (i := i) hz')
        (step left) (step right) (stays keptLeft) (stays keptRight)
      exact ⟨vs', le1.trans le, rest⟩
    | false =>
      rw [Bool.cond_false]
      have out : i ∉ results := fun mem => by rw [isIn_iff.2 mem] at hi; cases hi
      cases hk : isIn i kept with
      | true =>
        rw [Bool.cond_true]
        have mem := isIn_iff.1 hk
        refine ih sound own other (fun j => ?_) (fun j => ?_) keptLeft keptRight
        · rcases left j with hj | same
          · rcases List.mem_cons.1 hj with rfl | hj
            · exact .inr (keptLeft j mem out).symm
            · exact .inl hj
          · exact .inr same
        · rcases right j with hj | same
          · rcases List.mem_cons.1 hj with rfl | hj
            · exact .inr (keptRight j mem out).symm
            · exact .inl hj
          · exact .inr same
      | false =>
        rw [Bool.cond_false, Sat.ready_eq]
        obtain ⟨vs1, le1, sound1, hz⟩ := Paths.unknown_holds sound (read r' i)
        obtain ⟨vs2, le2, sound2, hz'⟩ := Paths.unknown_holds sound1 (read q' i)
        obtain ⟨vs', le, rest⟩ := ih (t := ⟨t.own.put i t.rows.next, t.other.put i (t.rows.next + 1), _⟩) sound2
          ((own.mono (le1.trans le2)).put (i := i) (hz.mono le2)) ((other.mono (le1.trans le2)).put (i := i) hz')
          (step left) (step right) (stays keptLeft) (stays keptRight)
        exact ⟨vs', (le1.trans le2).trans le, rest⟩

theorem Two.Holds.swap (holds : t.Holds f S T s₀ t₀ vs now wait) : t.swap.Holds f T S t₀ s₀ vs wait now :=
  ⟨holds.rows, holds.other, holds.own, fun a l r free free' => (holds.same a r l free' free).symm⟩

theorem Two.Filled.swap (filled : t.Filled vs) : t.swap.Filled vs := ⟨filled.rows, filled.other, filled.own⟩

theorem Half.depth_holds {d : Nat} (sound : s.Sound vs anywhere) (own : h.At f S s₀ vs now)
    (room : f.stack ≤ (read s₀.regs 2#5).toNat) (hd : h.depth f s = some d) :
    (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat ∧ d % 16 = 0 ∧ d ≤ f.stack := by
  obtain ⟨k, hk, hd⟩ := Option.bind_eq_some_iff.1 hd
  rw [Sat.ready_eq] at hd
  obtain ⟨ok, rfl⟩ := some_of_bif hd
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨reg, whole⟩, small⟩ := ok
  have reg := Nat.eq_of_beq_eq_true reg
  have address := Half.key_holds sound own hk
  rw [BitVec.add_zero, keyAddress, reg] at address
  have address := congrArg BitVec.toNat address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at address
  have : (read s₀.regs 2#5).toNat < 2 ^ 32 := (read s₀.regs 2#5).isLt
  refine ⟨?_, Nat.eq_of_beq_eq_true whole, small⟩
  rw [← address]
  change ((read s₀.regs 2#5).toNat + _) % _ + _ = _
  omega

theorem Half.above_mem {k d : Nat} {z : Option Nat} (mem : (k, z) ∈ (h.above d).cells) :
    (k, z) ∈ h.cells ∧ 4294967296 - d ≤ k % 4294967296 :=
  (List.mem_filter.1 mem).imp id fun h => Nat.le_of_ble_eq_true h

/-- What is true of both sides whenever they are at a call. -/
structure Two.Between (f : Function) (S T : Stack) (s₀ t₀ : RV32.State) (vs : List Word) (t : Two)
    (now wait : RV32.State) : Prop where
  holds : t.Holds f S T s₀ t₀ vs now wait
  /-- the stack of the caller is as it was -/
  savedLeft : ∀ a, S.Has a → ¬ S.Free s₀.regs a → now.mem a = s₀.mem a
  savedRight : ∀ a, T.Has a → ¬ T.Free t₀.regs a → wait.mem a = t₀.mem a

/-- The bytes with a row are in the stack. -/
theorem Half.At.free_outside (own : h.At f S s₀ vs now) (ready : f.Ready S s₀.regs) {a : Word} (out : ¬ S.Has a) :
    h.Free s₀.regs a := fun k z mem same => by
  obtain ⟨_, low, _, address⟩ := frame_address (own.keys k z mem) (Nat.le_of_add_left_le ready.room)
  have address := address Nat.one_pos
  have room := ready.room
  have inside := ready.inside
  have := Nat.mod_lt k (show 4294967296 > 0 by decide)
  exact out ⟨by rw [same]; omega, by rw [same]; omega⟩

/-- One side of a call that is ready, and what it is afterwards. -/
theorem Half.above_holds {d : Nat} {s' : RV32.State} (ready : f.Ready S s₀.regs) (own : h.At f S s₀ vs now)
    (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat) (small : d + g.stack ≤ f.stack)
    (none : g.memory = []) (keeps : g.Keeps S now s') :
    ∀ k z, (k, some z) ∈ (h.above d).cells → bytesOf s₀.regs s'.mem k = bytesOf s₀.regs now.mem k := by
  intro k z mem
  obtain ⟨mem, high⟩ := above_mem mem
  have room := ready.room
  have inside := ready.inside
  obtain ⟨_, _, _, address⟩ := frame_address (own.keys k z mem) (Nat.le_of_add_left_le room)
  have address := address Nat.one_pos
  refine keeps.bytes _ ⟨?_, ?_⟩ (fun free => ?_) (by simp [none])
  · omega
  · have := Nat.mod_lt k (show 4294967296 > 0 by decide); omega
  · have := free.2; omega

theorem Function.ready_below {d : Nat} (ready : f.Ready S s₀.regs) (none : g.memory = [])
    (conditions : ∀ cond ∈ g.assume, cond.Holds now.regs)
    (depth : (read now.regs 2#5).toNat + d = (read s₀.regs 2#5).toNat) (whole : d % 16 = 0)
    (small : d + g.stack ≤ f.stack) : g.Ready S now.regs := by
  have aligned := ready.aligned
  have room := ready.room
  have inside := ready.inside
  exact ⟨by omega, by omega, by omega, by simp [none], by simp [none], conditions⟩

theorem Two.call_holds (left : f.Ready S s₀.regs) (right : f.Ready T t₀.regs)
    (between : t.Between f S T s₀ t₀ vs now wait) (met : Met (t.asked g) vs)
    (conditionsLeft : ∀ cond ∈ g.assume, cond.Holds now.regs)
    (conditionsRight : ∀ cond ∈ g.assume, cond.Holds wait.regs)
    (run : t.call f g = some t') :
    g.Alike S T now wait ∧ ∀ s' t'', g.Answers S T now wait s' t'' →
      ∃ vs', vs <+: vs' ∧ t'.Between f S T s₀ t₀ vs' s' t'' := by
  obtain ⟨sound, own, other, same⟩ := between.holds
  obtain ⟨none, run⟩ : g.memory.isEmpty = true ∧ _ := by
    unfold Two.call at run
    cases none : g.memory.isEmpty <;> rw [none] at run
    · cases run
    · exact ⟨rfl, run⟩
  have none := List.isEmpty_iff.1 none
  obtain ⟨d, hd, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨d', hd', run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨small, rfl⟩ := some_of_bif run
  simp only [Bool.and_eq_true, Nat.ble_eq] at small
  obtain ⟨depth, whole, _⟩ := Half.depth_holds sound own (Nat.le_of_add_left_le left.room) hd
  obtain ⟨depth', whole', _⟩ := Half.depth_holds sound other (Nat.le_of_add_left_le right.room) hd'
  have outside {use : Calls.Memory → Bool} {a b : Word}
      (hab : Partners (g.memory.filter use) S T now.regs wait.regs a b) : a = b ∧ ¬ S.Has a ∧ ¬ T.Has a := by
    cases hab with
    | part hp => rw [none] at hp; cases hp
    | outside left right => exact ⟨rfl, left, right⟩
  refine ⟨⟨Function.ready_below left none conditionsLeft depth whole small.1,
    Function.ready_below right none conditionsRight depth' whole' small.2, fun i hi => ?_, fun a b hab => ?_,
    fun a b a' b' hab hab' => ?_⟩, fun s' t'' answers => ?_⟩
  · refine met _ (List.mem_map.2 ⟨i, ?_, rfl⟩) _ _ (own.holds.reg i) (other.holds.reg i)
    rcases hi with h | h | h | h <;> simp [h]
  · obtain ⟨rfl, l, r⟩ := outside hab
    exact same a l r (own.free_outside left l) (other.free_outside right r)
  · cases hab with
    | part hp => rw [none] at hp; cases hp
    | outside =>
      cases hab' with
      | part hp => rw [none] at hp; cases hp
      | outside => exact Iff.rfl
  · obtain ⟨vs', le, sound', own', other', cells, cells', shift, shift'⟩ :=
      Two.renew_holds (results := g.results) (regs := changeable) (t := ⟨t.own.above d, t.other.above d', t.rows⟩)
        (r := now.regs) (r' := s'.regs) (q := wait.regs) (q' := t''.regs) (val := bytesOf s₀.regs s'.mem)
        (val' := bytesOf t₀.regs t''.mem) sound
        ⟨own.holds.reg, fun k z mem => by
          rw [Half.above_holds left own depth small.1 none answers.left k z mem]
          exact own.holds.cell k z (Half.above_mem mem).1⟩
        ⟨other.holds.reg, fun k z mem => by
          rw [Half.above_holds right other depth' small.2 none answers.right k z mem]
          exact other.holds.cell k z (Half.above_mem mem).1⟩
        (fun i => by
          by_cases zero : i = 0#5
          · exact .inr (by simp [RV32.read, zero])
          · exact .inl (by revert zero; revert i; decide))
        (fun i => by
          by_cases zero : i = 0#5
          · exact .inr (by simp [RV32.read, zero])
          · exact .inl (by revert zero; revert i; decide))
        answers.results answers.left.registers answers.right.registers
    refine ⟨vs', le, ⟨sound', ⟨own', fun i => ?_, fun k z mem => ?_⟩, ⟨other', fun i => ?_, fun k z mem => ?_⟩,
      fun a l r _ _ => answers.bytes a a (.outside l r)⟩, fun a has free => ?_, fun a has free => ?_⟩
    · rw [shift]; exact (own.start i).mono le
    · rw [cells] at mem; exact own.keys k z (Half.above_mem mem).1
    · rw [shift']; exact (other.start i).mono le
    · rw [cells'] at mem; exact other.keys k z (Half.above_mem mem).1
    · exact (answers.left.bytes a has (fun h => free ⟨h.1, by have := h.2; omega⟩) (by simp [none])).trans
        (between.savedLeft a has free)
    · exact (answers.right.bytes a has (fun h => free ⟨h.1, by have := h.2; omega⟩) (by simp [none])).trans
        (between.savedRight a has free)

/-- The rows for the conditions fit, and the conditions hold if the goals are met. -/
theorem Two.demand_holds {assume : List Cond} {goals : List (Nat × Nat)} (between : t.Between f S T s₀ t₀ vs now wait)
    (run : t.demand assume = some (goals, t')) :
    ∃ vs', vs <+: vs' ∧ t'.Between f S T s₀ t₀ vs' now wait ∧ (Met goals vs' →
      (∀ cond ∈ assume, cond.Holds now.regs) ∧ ∀ cond ∈ assume, cond.Holds wait.regs) := by
  obtain ⟨⟨left, s1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨⟨right, s2⟩, run2, same⟩ := Option.map_eq_some_iff.1 run
  cases same
  obtain ⟨vs1, le1, sound1, all1⟩ := Half.demand_holds between.holds.own.holds between.holds.rows run1
  obtain ⟨vs2, le2, sound2, all2⟩ := Half.demand_holds (between.holds.other.holds.mono le1) sound1 run2
  refine ⟨vs2, le1.trans le2, ⟨⟨sound2, between.holds.own.mono (le1.trans le2),
    between.holds.other.mono (le1.trans le2), between.holds.same⟩, between.savedLeft, between.savedRight⟩,
    fun met => ⟨all1 fun g hg v v' hv hv' => ?_, all2 fun g hg => met g (List.mem_append_right _ hg)⟩⟩
  exact met g (List.mem_append_left _ hg) v v' (hv.mono le2) (hv'.mono le2)

theorem Two.demand_filled {assume : List Cond} {goals : List (Nat × Nat)} (filled : t.Filled vs)
    (run : t.demand assume = some (goals, t')) : ∃ vs', vs <+: vs' ∧ t'.Filled vs' := by
  obtain ⟨sound, ⟨r, val, own⟩, ⟨q, val', other⟩⟩ := filled
  obtain ⟨⟨left, s1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨⟨right, s2⟩, run2, same⟩ := Option.map_eq_some_iff.1 run
  cases same
  obtain ⟨vs1, le1, sound1, _⟩ := Half.demand_holds own sound run1
  obtain ⟨vs2, le2, sound2, _⟩ := Half.demand_holds (other.mono le1) sound1 run2
  exact ⟨vs2, le1.trans le2, sound2, ⟨r, val, own.mono (le1.trans le2)⟩, ⟨q, val', other.mono (le1.trans le2)⟩⟩

/-- The rows of a call can always be filled. -/
theorem Two.call_filled (filled : t.Filled vs) (run : t.call f g = some t') : ∃ vs', vs <+: vs' ∧ t'.Filled vs' := by
  obtain ⟨sound, ⟨r, val, own⟩, ⟨q, val', other⟩⟩ := filled
  obtain ⟨_, run⟩ : g.memory.isEmpty = true ∧ _ := by
    unfold Two.call at run
    cases none : g.memory.isEmpty <;> rw [none] at run
    · cases run
    · exact ⟨rfl, run⟩
  obtain ⟨d, _, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨d', _, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨_, rfl⟩ := some_of_bif run
  have (i : Reg) : read (fun i => if i ∈ g.results then r i else q i) i =
      if i ∈ g.results then read r i else read q i := by
    by_cases zero : i = 0#5 <;> by_cases mem : i ∈ g.results <;> simp [RV32.read, zero, mem]
  obtain ⟨vs', le, sound', own', other', _⟩ :=
    Two.renew_holds (results := g.results) (regs := changeable) (t := ⟨t.own.above d, t.other.above d', t.rows⟩)
      (r := r) (r' := r) (q := q) (q' := fun i => if i ∈ g.results then r i else q i) sound
      ⟨own.reg, fun k z mem => own.cell k z (Half.above_mem mem).1⟩
      ⟨other.reg, fun k z mem => other.cell k z (Half.above_mem mem).1⟩ (fun _ => .inr rfl)
      (fun i => by
        by_cases zero : i = 0#5
        · exact .inr (by simp [RV32.read, zero])
        · exact .inl (by revert zero; revert i; decide))
      (fun i hi => by rw [this, ite_eq_left hi]) (fun _ _ _ => rfl) (fun i _ hi => by rw [this, ite_eq_right hi])
  exact ⟨vs', le, sound', ⟨_, _, own'⟩, ⟨_, _, other'⟩⟩

/-! ## What is true of a walk -/

theorem Where.Stands.state {w : Where} {p : Point} (stands : w.Stands vs now p) : p.state = now := by
  cases stands <;> rfl

theorem Where.Stands.mono {w : Where} {p : Point} (stands : w.Stands vs now p) (le : vs <+: vs') :
    w.Stands vs' now p :=
  match stands with
  | .at => .at
  | .call => .call
  | .exit hz => .exit (hz.mono le)

theorem Two.Between.swap (between : t.Between f S T s₀ t₀ vs now wait) : t.swap.Between f T S t₀ s₀ vs wait now :=
  ⟨between.holds.swap, between.savedRight, between.savedLeft⟩

/-- One side goes on up to its next call or its end. -/
theorem Two.run_between {side : Side} {n : Nat} {w w' : Where} {p : Point} (alone : f.memory = [])
    (memory : side.memory = f.regions s₀.regs) (ready : f.Ready S s₀.regs) (between : t.Between f S T s₀ t₀ vs now wait)
    (stands : w.Stands vs now p) (run : t.run f side.code side.named n w = some (w', t')) :
    ∃ vs' now' x, vs <+: vs' ∧ t'.Between f S T s₀ t₀ vs' now' wait ∧ w'.Stands vs' now' x ∧ side.Stops p x := by
  obtain ⟨vs', now', x, le, holds, stands', stops⟩ := run_holds memory ready between.holds stands run
  refine ⟨vs', now', x, le, ⟨holds, fun a has free => ?_, between.savedRight⟩, stands', stops⟩
  rw [← stands'.state, stops.mem fun g hg => ?_, stands.state]
  · exact between.savedLeft a has free
  · have room := ready.room
    rw [memory, Function.regions, alone] at hg
    cases List.mem_singleton.1 hg
    intro inside
    refine free ⟨has.1, ?_⟩
    have inside : (a - (read s₀.regs 2#5 - .ofNat 32 f.stack)).toNat + 1 ≤ f.stack := inside
    have : (read s₀.regs 2#5).toNat < 2 ^ 32 := (read s₀.regs 2#5).isLt
    have := a.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at inside
    have := has.1
    omega

/-- The goals of a walk are kept, and its rows can be filled from any rows that fit its beginning. -/
theorem walk_filled {c : Calls.Claim} {n events : Nat} {p q : Where} {goals last : List (Nat × Nat)} {rows : Paths}
    (filled : t.Filled vs) (run : walk c n events p q t goals = some (last, rows)) :
    (∀ g ∈ goals, g ∈ last) ∧ ∃ vs', vs <+: vs' ∧ rows.Sound vs' anywhere := by
  induction events generalizing t vs p q goals with
  | zero => cases run
  | succ events ih =>
    unfold walk at run
    obtain ⟨⟨p1, t1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨⟨q2, t2⟩, run2, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨vs1, le1, filled1⟩ := Two.run_filled filled run1
    obtain ⟨vs2, le2, filled2⟩ := Two.run_filled filled1.swap run2
    rcases p1 with _ | ⟨g, back⟩ | z <;> rcases q2 with _ | ⟨g', back'⟩ | z' <;> try (cases run; done)
    rotate_left
    · dsimp only at run
      obtain ⟨all, eq, old, _⟩ := withGoals_eq (t2.swap.returned c.function z z') goals fun goals => (goals, t2.rows)
      rw [eq] at run
      cases run
      exact ⟨old, vs2, le1.trans le2, filled2.rows⟩
    · dsimp only at run
      split at run
      · rename_i same
        obtain ⟨⟨asked, t3⟩, run3, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨vsd, led, filledd⟩ := Two.demand_filled filled2.swap run3
        have le2 := le2.trans led
        obtain ⟨after, called, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨all, eq, old, _⟩ := withGoals_eq (asked ++ t3.asked g) goals _
        rw [eq] at run
        cases returns : g.returns with
        | false =>
          rw [returns] at run
          cases run
          exact ⟨old, vsd, le1.trans le2, filledd.rows⟩
        | true =>
          rw [returns] at run
          obtain ⟨p3, _, run⟩ := Option.bind_eq_some_iff.1 run
          obtain ⟨q3, _, run⟩ := Option.bind_eq_some_iff.1 run
          obtain ⟨vs3, le3, filled3⟩ := Two.call_filled filledd called
          obtain ⟨keep, vs', le, sound⟩ := ih filled3 run
          exact ⟨fun g hg => keep g (old g hg), vs', ((le1.trans le2).trans le3).trans le, sound⟩
      · cases run

/-- If the goals are met in all rows that fit a walk, the two sides do the same. -/
theorem walk_same {c : Calls.Claim} {n events : Nat} {p q : Where} {P Q : Point} {goals last : List (Nat × Nat)}
    {rows : Paths} (alone : c.function.memory = []) (left : c.function.Ready S s₀.regs)
    (right : c.function.Ready T t₀.regs) (between : t.Between c.function S T s₀ t₀ vs now wait)
    (standsLeft : p.Stands vs now P) (standsRight : q.Stands vs wait Q)
    (met : ∀ vs, rows.Sound vs anywhere → Met last vs) (run : walk c n events p q t goals = some (last, rows)) :
    c.Same S T s₀ t₀ P Q := by
  induction events generalizing t vs p q goals now wait P Q with
  | zero => cases run
  | succ events ih =>
    unfold walk at run
    obtain ⟨⟨p1, t1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨⟨q2, t2⟩, run2, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨vs1, now1, x, le1, between1, stands1, stops1⟩ :=
      Two.run_between (side := c.leftSide s₀.regs) alone rfl left between standsLeft run1
    obtain ⟨vs2, wait2, y, le2, between2, stands2, stops2⟩ :=
      Two.run_between (side := c.rightSide t₀.regs) alone rfl right between1.swap
        (standsRight.mono le1) run2
    have both := between2.swap
    rcases p1 with _ | ⟨g, back⟩ | z <;> rcases q2 with _ | ⟨g', back'⟩ | z' <;> try (cases run; done)
    rotate_left
    · dsimp only at run
      obtain ⟨all, eq, _, new⟩ := withGoals_eq (t2.swap.returned c.function z z') goals fun goals => (goals, t2.rows)
      rw [eq] at run
      cases run
      have met : Met (t2.swap.returned c.function z z') vs2 := fun g hg v v' hv hv' => by
        rcases new g hg with same | mem
        · have hr := starts_getD vs2
          exact (hv _ hr).symm.trans ((congrArg _ same).trans (hv' _ hr))
        · exact met vs2 both.holds.rows g mem v v' hv hv'
      cases stands1 with
      | exit hz =>
      cases stands2 with
      | exit hz' =>
      have keepsLeft (i : Reg) (hi : i ∈ kept) (out : i ∉ c.function.results) :
          read now1.regs i = read s₀.regs i := by
        refine met (_, _) ?_ _ _ (both.holds.own.holds.reg i) (both.holds.own.start i)
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_filter.2 ⟨hi, ?_⟩, .head _⟩)
        cases h : isIn i c.function.results
        · rfl
        · exact absurd (isIn_iff.1 h) out
      have keepsRight (i : Reg) (hi : i ∈ kept) (out : i ∉ c.function.results) :
          read wait2.regs i = read t₀.regs i := by
        refine met (_, _) ?_ _ _ (both.holds.other.holds.reg i) (both.holds.other.start i)
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_filter.2 ⟨hi, ?_⟩, .tail _ (.head _)⟩)
        cases h : isIn i c.function.results
        · rfl
        · exact absurd (isIn_iff.1 h) out
      have outside {a : Word} (l : ¬ S.Has a) (r : ¬ T.Has a) : now1.mem a = wait2.mem a :=
        both.holds.same a l r (both.holds.own.free_outside left l) (both.holds.other.free_outside right r)
      refine .exit stops1 stops2 ?_ ?_ ⟨⟨keepsLeft, fun a has free _ => both.savedLeft a has free⟩,
        ⟨keepsRight, fun a has free _ => both.savedRight a has free⟩, fun i hi => ?_, fun a b hab => ?_⟩
      · exact congrArg (· &&& _) (met (_, _) (.head _) _ _ (hz.mono le2) (both.holds.own.start 1#5))
      · exact congrArg (· &&& _) (met (_, _) (.tail _ (.head _)) _ _ hz' (both.holds.other.start 1#5))
      · exact met (_, _) (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩)))) _ _
          (both.holds.own.holds.reg i) (both.holds.other.holds.reg i)
      · cases hab with
        | part hp => rw [alone] at hp; cases hp
        | outside l r => exact outside l r
    · dsimp only at run
      split at run
      · rename_i same
        cases same
        obtain ⟨⟨asked, t3⟩, run3, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨vs2, led, both, conditions⟩ := Two.demand_holds both run3
        obtain ⟨after, called, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨all, eq, _, new⟩ := withGoals_eq (asked ++ t3.asked g) goals _
        rw [eq] at run
        have filled2 := both.holds.filled
        have ⟨last2, vs3, le3, sound3⟩ : (∀ g ∈ all, g ∈ last) ∧ ∃ vs3, vs2 <+: vs3 ∧ rows.Sound vs3 anywhere := by
          cases returns : g.returns with
          | false =>
            rw [returns] at run
            cases run
            exact ⟨fun _ h => h, vs2, List.prefix_rfl, filled2.rows⟩
          | true =>
            rw [returns] at run
            obtain ⟨p3, _, run⟩ := Option.bind_eq_some_iff.1 run
            obtain ⟨q3, _, run⟩ := Option.bind_eq_some_iff.1 run
            obtain ⟨vs3, le3, filled3⟩ := Two.call_filled filled2 called
            obtain ⟨keep, vs', le, sound⟩ := walk_filled filled3 run
            exact ⟨keep, vs', le3.trans le, sound⟩
        have met2 : Met (asked ++ t3.asked g) vs2 := fun g hg v v' hv hv' => by
          rcases new g hg with same | mem
          · have hr := starts_getD vs2
            exact (hv _ hr).symm.trans ((congrArg _ same).trans (hv' _ hr))
          · exact met vs3 sound3 g (last2 g mem) v v' (hv.mono le3) (hv'.mono le3)
        obtain ⟨alike, rest⟩ := Two.call_holds left right both
          (fun g hg => met2 g (List.mem_append_right _ hg))
          (conditions fun g hg => met2 g (List.mem_append_left _ hg)).1
          (conditions fun g hg => met2 g (List.mem_append_left _ hg)).2 called
        cases stands1 with
        | call =>
        cases stands2 with
        | call =>
        refine .call stops1 stops2 alike fun returns s' t' answers => ?_
        rw [returns] at run
        obtain ⟨p3, hp, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨q3, hq, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨vs4, le4, between4⟩ := rest s' t' answers
        have standsp := Where.comeBack_stands (side := c.leftSide s₀.regs) (now := s') both.holds.rows
          (both.holds.own.holds.reg 1#5) hp
        have standsq := Where.comeBack_stands (side := c.rightSide t₀.regs) (now := t') both.holds.rows
          (both.holds.other.holds.reg 1#5) hq
        exact ih between4 (standsp.mono le4) (standsq.mono le4) run
      · cases run

end Matchmark.Prove.Sat
