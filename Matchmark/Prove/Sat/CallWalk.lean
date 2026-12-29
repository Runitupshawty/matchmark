/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.CallMemory

/-!
# Both sides, call by call

`walk` follows both sides of a claim from one call to the next and collects goals: pairs of rows that have to hold the
same. At a call these are the registers and the memory that the function can see, at the end what the caller can see.
After a call both sides have one new row for each result. A register that the call may change gets a new row on each side.

All goals go into one problem for the solver. The rows that later calls add say nothing about earlier rows, so what
contradicts a goal that fails also does so without them.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-! ## A call -/

/-- `t`, seen from the other side -/
def Two.swap (t : Two) : Two :=
  ⟨t.other, t.own, t.rows, t.ties.map fun tie => ⟨tie.other, tie.own, tie.size⟩⟩

/-- The register is in this row from now on. -/
def Half.put (h : Half) (i : Reg) (z : Nat) : Half := { h with row := setRow h.row i z }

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
      ready t.rows.next fun z => renew results rest ⟨t.own.put i z, t.other.put i z, { t.rows with next := z + 1 }, t.ties⟩
    else bif isIn i kept then renew results rest t
    else ready t.rows.next fun z =>
      renew results rest ⟨t.own.put i z, t.other.put i (z + 1), { t.rows with next := z + 2 }, t.ties⟩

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

/-- The two sides at a call of `g`, with the rows of the memory that have to hold the same, and the sides behind it. -/
def Two.call (f g : Function) (t : Two) : Option (List (Nat × Nat) × Two) :=
  (t.own.depth f t.rows).bind fun d => (t.other.depth f t.rows).bind fun d' =>
  (t.spots f d d' g.memory).bind fun xs =>
    bif (d + g.stack).ble f.stack && (d' + g.stack).ble f.stack && xs.all fun x => xs.all (x.fits f) then
      (t.needs f ((xs.filter (·.use ≠ .fill)).map (·.toTie))).map fun goals =>
        (goals, Two.renew g.results changeable (t.after f d d' xs))
    else none

/-- The memory that a caller of `f` can see at the end. -/
def finals (f : Function) : List Tie :=
  (f.memory.filter (·.use ≠ .scratch)).map fun p => ⟨keyOf p.reg.toNat p.offset, keyOf p.reg.toNat p.offset, p.size⟩

/-- Follows both sides for so many calls, with at most `n` instructions of each side between two of them. -/
def walk (c : Calls.Claim) (n : Nat) : Nat → Where → Where → Two → List (Nat × Nat) →
    Option (List (Nat × Nat) × Paths)
  | 0, _, _, _, _ => none
  | events + 1, p, q, t, goals =>
    (t.run c.function c.left (c.calls.map fun f => (f.left, f)) n p).bind fun (p, t) =>
    (t.swap.run c.function c.right (c.calls.map fun f => (f.right, f)) n q).bind fun (q, t) =>
    match p, q with
    | .exit z, .exit z' => (t.swap.needs c.function (finals c.function)).map fun bytes =>
        withGoals (bytes ++ t.swap.returned c.function z z') goals fun goals => (goals, t.rows)
    | .call g back, .call g' back' =>
      if g = g' then
        (t.swap.demand g.assume).bind fun (conditions, t) =>
        (t.call c.function g).bind fun (bytes, after) => withGoals (bytes ++ (conditions ++ t.asked g)) goals fun goals =>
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
      (t.renew results regs).own.shift = t.own.shift ∧ (t.renew results regs).other.shift = t.other.shift ∧
      (t.renew results regs).ties = t.ties := by
  induction regs generalizing t vs r q with
  | nil =>
    exact ⟨vs, List.prefix_rfl, sound, own.like fun i => (left i).resolve_left List.not_mem_nil,
      other.like fun i => (right i).resolve_left List.not_mem_nil, rfl, rfl, rfl, rfl, rfl⟩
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
      obtain ⟨vs', le, rest⟩ := ih (t := ⟨t.own.put i t.rows.next, t.other.put i t.rows.next, _, _⟩) sound1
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
        obtain ⟨vs', le, rest⟩ := ih (t := ⟨t.own.put i t.rows.next, t.other.put i (t.rows.next + 1), _, _⟩) sound2
          ((own.mono (le1.trans le2)).put (i := i) (hz.mono le2)) ((other.mono (le1.trans le2)).put (i := i) hz')
          (step left) (step right) (stays keptLeft) (stays keptRight)
        exact ⟨vs', (le1.trans le2).trans le, rest⟩

theorem Two.Holds.swap (holds : t.Holds f S T s₀ t₀ vs now wait) : t.swap.Holds f T S t₀ s₀ vs wait now :=
  ⟨holds.rows, holds.other, holds.own, fun a b tied free free' => by
    refine (holds.same b a ?_ free' free).symm
    cases tied with
    | outside l r => exact .outside r l
    | tie mem hj => obtain ⟨tie, old, rfl⟩ := List.mem_map.1 mem; exact .tie old hj,
  fun tie mem => by obtain ⟨tie, old, rfl⟩ := List.mem_map.1 mem; exact (holds.tied tie old).symm⟩

theorem Two.Filled.swap (filled : t.Filled vs) : t.swap.Filled vs := ⟨filled.rows, filled.other, filled.own⟩

/-- What is true of both sides whenever they are at a call. -/
structure Two.Between (f : Function) (S T : Stack) (s₀ t₀ : RV32.State) (vs : List Word) (t : Two)
    (now wait : RV32.State) : Prop where
  holds : t.Holds f S T s₀ t₀ vs now wait
  /-- the stack of the caller is as it was, except for the parts that the function may write to -/
  savedLeft : ∀ a, S.Has a → ¬ S.Free s₀.regs a → (∀ p ∈ f.memory, (p.region s₀.regs).Has a 1 → p.use = .read) →
    now.mem a = s₀.mem a
  savedRight : ∀ a, T.Has a → ¬ T.Free t₀.regs a → (∀ p ∈ f.memory, (p.region t₀.regs).Has a 1 → p.use = .read) →
    wait.mem a = t₀.mem a

/-- The registers that count as shared hold the same on both sides. -/
theorem _root_.Matchmark.Calls.Function.Alike.shared (alike : f.Alike S T s₀ t₀) {i : Reg}
    (h : shared f i.toNat = true) : read s₀.regs i = read t₀.regs i := by
  simp only [Sat.shared, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · have : i = 0#5 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)
    simp [RV32.read, this]
  · exact alike.registers i (.inr (.inr (.inl (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)))))
  · exact alike.registers i (.inr (.inr (.inr (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)))))
  · rcases List.mem_append.1 (isIn_iff.1 h) with h | h
    · exact alike.registers i (.inl h)
    · exact alike.registers i (.inr (.inl h))

/-- The registers for the parts of memory hold the same on both sides. -/
theorem shared_holds {f : Function} (known : ∀ p ∈ f.memory, p.reg = 2#5 ∨ shared f p.reg.toNat = true)
    (alike : f.Alike S T s₀ t₀) : Shared f s₀.regs t₀.regs := fun p hp other =>
  alike.shared ((known p hp).resolve_left other)

theorem Two.call_eq {bytes : List (Nat × Nat)} (run : t.call f g = some (bytes, t')) : ∃ d d' xs,
    t.own.depth f t.rows = some d ∧ t.other.depth f t.rows = some d' ∧ t.spots f d d' g.memory = some xs ∧
      d + g.stack ≤ f.stack ∧ d' + g.stack ≤ f.stack ∧ (∀ x ∈ xs, ∀ y ∈ xs, x.fits f y = true) ∧
      t.needs f ((xs.filter (·.use ≠ .fill)).map (·.toTie)) = some bytes ∧
      t' = Two.renew g.results changeable (t.after f d d' xs) := by
  obtain ⟨d, hd, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨d', hd', run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨xs, hx, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨ok, run⟩ := of_bif run
  obtain ⟨goals, needs, same⟩ := Option.map_eq_some_iff.1 run
  cases same
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at ok
  exact ⟨d, d', xs, hd, hd', hx, ok.1.1, ok.1.2, ok.2, needs, rfl⟩

theorem mem_changeable (i : Reg) {r r' : Regs} : i ∈ changeable ∨ read r i = read r' i := by
  by_cases zero : i = 0#5
  · exact .inr (by simp [RV32.read, zero])
  · exact .inl (by revert zero; revert i; decide)

theorem Two.call_holds {bytes : List (Nat × Nat)} (alike : f.Alike S T s₀ t₀) (known : Shared f s₀.regs t₀.regs)
    (between : t.Between f S T s₀ t₀ vs now wait) (met : Met (t.asked g) vs) (metBytes : Met bytes vs)
    (conditionsLeft : ∀ cond ∈ g.assume, cond.Holds now.regs)
    (conditionsRight : ∀ cond ∈ g.assume, cond.Holds wait.regs)
    (run : t.call f g = some (bytes, t')) :
    g.Alike S T now wait ∧ ∀ s' t'', g.Answers S T now wait s' t'' →
      ∃ vs', vs <+: vs' ∧ t'.Between f S T s₀ t₀ vs' s' t'' := by
  have left := alike.left
  have right := alike.right
  have holds := between.holds
  obtain ⟨d, d', xs, hd, hd', hx, small, small', fits, needs, rfl⟩ := Two.call_eq run
  obtain ⟨depth, whole, less⟩ := Half.depth_holds holds.rows holds.own (Nat.le_of_add_left_le left.room) hd
  obtain ⟨depth', whole', less'⟩ := Half.depth_holds holds.rows holds.other (Nat.le_of_add_left_le right.room) hd'
  obtain ⟨spots, parts⟩ := Two.spots_holds holds hx
  have found : Two.Found f g s₀ t₀ now wait d d' xs := ⟨spots, parts, depth, depth', small, small'⟩
  obtain ⟨same, outside⟩ := Two.needs_holds left right known holds (fun tie mem => by
    obtain ⟨x, inside, rfl⟩ := List.mem_map.1 mem
    exact found.here (List.mem_filter.1 inside).1) needs metBytes
  refine ⟨found.alike alike whole whole' conditionsLeft conditionsRight (fun i hi => ?_) fits
    (fun x mem use => same x.toTie (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mem, decide_eq_true use⟩, rfl⟩)) outside,
    fun s' t'' answers => ?_⟩
  · refine met _ (List.mem_map.2 ⟨i, ?_, rfl⟩) _ _ (holds.own.holds.reg i) (holds.other.holds.reg i)
    rcases hi with h | h | h | h <;> simp [h]
  · obtain ⟨vs', le, sound', own', other', cells, cells', shift, shift', ties⟩ :=
      Two.renew_holds (results := g.results) (regs := changeable) (t := t.after f d d' xs)
        (r := now.regs) (r' := s'.regs) (q := wait.regs) (q' := t''.regs) holds.rows
        (found.left.after_holds left depth less answers.left holds.own)
        (found.right.after_holds right depth' less' answers.right holds.other)
        (fun i => mem_changeable i) (fun i => mem_changeable i)
        answers.results answers.left.registers answers.right.registers
    refine ⟨vs', le, ⟨sound', ⟨own', fun i => ?_, fun c mem => ?_⟩, ⟨other', fun i => ?_, fun c mem => ?_⟩,
      fun a b tied free free' => ?_, ?_⟩, fun a has free only => ?_, fun a has free only => ?_⟩
    · rw [shift]; exact (holds.own.start i).mono le
    · rw [cells] at mem; exact holds.own.keys c (Half.after_mem mem).1
    · rw [shift']; exact (holds.other.start i).mono le
    · rw [cells'] at mem; exact holds.other.keys c (Half.after_mem mem).1
    · rw [ties] at tied
      refine found.same left right holds answers tied ?_ ?_
      · unfold Half.Free at free ⊢; rwa [cells] at free
      · unfold Half.Free at free' ⊢; rwa [cells'] at free'
    · rw [ties]; exact found.tied holds
    · exact (found.left.saved left depth less answers.left has free only).trans (between.savedLeft a has free only)
    · exact (found.right.saved right depth' less' answers.right has free only).trans
        (between.savedRight a has free only)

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
    between.holds.other.mono (le1.trans le2), between.holds.same, between.holds.tied⟩, between.savedLeft, between.savedRight⟩,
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
theorem Two.call_filled {bytes : List (Nat × Nat)} (filled : t.Filled vs) (run : t.call f g = some (bytes, t')) :
    ∃ vs', vs <+: vs' ∧ t'.Filled vs' := by
  obtain ⟨sound, ⟨r, val, own⟩, ⟨q, val', other⟩⟩ := filled
  obtain ⟨d, d', xs, _, _, _, _, _, _, _, rfl⟩ := Two.call_eq run
  have (i : Reg) : read (fun i => if i ∈ g.results then r i else q i) i =
      if i ∈ g.results then read r i else read q i := by
    by_cases zero : i = 0#5 <;> by_cases mem : i ∈ g.results <;> simp [RV32.read, zero, mem]
  obtain ⟨vs', le, sound', own', other', _⟩ :=
    Two.renew_holds (results := g.results) (regs := changeable) (t := t.after f d d' xs)
      (r := r) (r' := r) (q := q) (q' := fun i => if i ∈ g.results then r i else q i) sound
      ⟨own.reg, fun k z mem => own.cell k z (Half.after_mem mem).1⟩
      ⟨other.reg, fun k z mem => other.cell k z (Half.after_mem mem).1⟩ (fun _ => .inr rfl)
      (fun i => mem_changeable i)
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
theorem Two.run_between {side : Side} {n : Nat} {w w' : Where} {p : Point}
    (memory : side.memory = f.regions s₀.regs) (ready : f.Ready S s₀.regs) (right : f.Ready T t₀.regs)
    (between : t.Between f S T s₀ t₀ vs now wait) (stands : w.Stands vs now p)
    (run : t.run f side.code side.named n w = some (w', t')) :
    ∃ vs' now' x, vs <+: vs' ∧ t'.Between f S T s₀ t₀ vs' now' wait ∧ w'.Stands vs' now' x ∧ side.Stops p x := by
  obtain ⟨vs', now', x, le, holds, stands', stops⟩ := run_holds memory ready right between.holds stands run
  refine ⟨vs', now', x, le, ⟨holds, fun a has free only => ?_, between.savedRight⟩, stands', stops⟩
  rw [← stands'.state, stops.mem fun g hg writes => ?_, stands.state]
  · exact between.savedLeft a has free only
  · have room := ready.room
    rw [memory] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · intro inside
      refine free ⟨has.1, ?_⟩
      have inside : (a - (read s₀.regs 2#5 - .ofNat 32 f.stack)).toNat + 1 ≤ f.stack := inside
      have : (read s₀.regs 2#5).toNat < 2 ^ 32 := (read s₀.regs 2#5).isLt
      have := a.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at inside
      have := has.1
      omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      intro inside
      simp [Memory.region, only p hp inside] at writes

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
    · obtain ⟨bytes, _, same⟩ := Option.map_eq_some_iff.1 run
      obtain ⟨all, eq, old, _⟩ :=
        withGoals_eq (bytes ++ t2.swap.returned c.function z z') goals fun goals => (goals, t2.rows)
      rw [eq] at same
      cases same
      exact ⟨old, vs2, le1.trans le2, filled2.rows⟩
    · dsimp only at run
      split at run
      · rename_i same
        obtain ⟨⟨asked, t3⟩, run3, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨vsd, led, filledd⟩ := Two.demand_filled filled2.swap run3
        have le2 := le2.trans led
        obtain ⟨⟨bytes, after⟩, called, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨all, eq, old, _⟩ := withGoals_eq (bytes ++ (asked ++ t3.asked g)) goals _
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
    {rows : Paths} (alike : c.function.Alike S T s₀ t₀) (known : Shared c.function s₀.regs t₀.regs)
    (between : t.Between c.function S T s₀ t₀ vs now wait)
    (standsLeft : p.Stands vs now P) (standsRight : q.Stands vs wait Q)
    (met : ∀ vs, rows.Sound vs anywhere → Met last vs) (run : walk c n events p q t goals = some (last, rows)) :
    c.Same S T s₀ t₀ P Q := by
  have left := alike.left
  have right := alike.right
  induction events generalizing t vs p q goals now wait P Q with
  | zero => cases run
  | succ events ih =>
    unfold walk at run
    obtain ⟨⟨p1, t1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨⟨q2, t2⟩, run2, run⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨vs1, now1, x, le1, between1, stands1, stops1⟩ :=
      Two.run_between (side := c.leftSide s₀.regs) rfl left right between standsLeft run1
    obtain ⟨vs2, wait2, y, le2, between2, stands2, stops2⟩ :=
      Two.run_between (side := c.rightSide t₀.regs) rfl right left between1.swap
        (standsRight.mono le1) run2
    have both := between2.swap
    rcases p1 with _ | ⟨g, back⟩ | z <;> rcases q2 with _ | ⟨g', back'⟩ | z' <;> try (cases run; done)
    rotate_left
    · obtain ⟨bytes, needs, same⟩ := Option.map_eq_some_iff.1 run
      obtain ⟨all, eq, _, new⟩ :=
        withGoals_eq (bytes ++ t2.swap.returned c.function z z') goals fun goals => (goals, t2.rows)
      rw [eq] at same
      cases same
      have met : Met (bytes ++ t2.swap.returned c.function z z') vs2 := fun g hg v v' hv hv' => by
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
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_filter.2 ⟨hi, ?_⟩, .head _⟩))
        cases h : isIn i c.function.results
        · rfl
        · exact absurd (isIn_iff.1 h) out
      have keepsRight (i : Reg) (hi : i ∈ kept) (out : i ∉ c.function.results) :
          read wait2.regs i = read t₀.regs i := by
        refine met (_, _) ?_ _ _ (both.holds.other.holds.reg i) (both.holds.other.start i)
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_filter.2 ⟨hi, ?_⟩, .tail _ (.head _)⟩))
        cases h : isIn i c.function.results
        · rfl
        · exact absurd (isIn_iff.1 h) out
      obtain ⟨finals, outside⟩ := Two.needs_holds left right known both.holds (fun tie mem => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
        exact ⟨.inr ⟨p, (List.mem_filter.1 hp).1, inPart_keyOf p⟩, .inr ⟨p, (List.mem_filter.1 hp).1, inPart_keyOf p⟩⟩)
        needs fun g hg => met g (List.mem_append_left _ hg)
      refine .exit stops1 stops2 ?_ ?_ ⟨⟨keepsLeft, both.savedLeft⟩,
        ⟨keepsRight, both.savedRight⟩, fun i hi => ?_, fun a b hab => ?_⟩
      · exact congrArg (· &&& _) (met (_, _) (List.mem_append_right _ (.head _)) _ _ (hz.mono le2) (both.holds.own.start 1#5))
      · exact congrArg (· &&& _) (met (_, _) (List.mem_append_right _ (.tail _ (.head _))) _ _ hz' (both.holds.other.start 1#5))
      · exact met (_, _) (List.mem_append_right _
          (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩))))) _ _
          (both.holds.own.holds.reg i) (both.holds.other.holds.reg i)
      · cases hab with
        | part hp hn =>
          have := finals _ (List.mem_map.2 ⟨_, hp, rfl⟩) _ hn
          rwa [keyAddress_keyOf, keyAddress_keyOf] at this
        | outside l r => exact outside _ l r
    · dsimp only at run
      split at run
      · rename_i same
        cases same
        obtain ⟨⟨asked, t3⟩, run3, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨vs2, led, both, conditions⟩ := Two.demand_holds both run3
        obtain ⟨⟨bytes, after⟩, called, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨all, eq, _, new⟩ := withGoals_eq (bytes ++ (asked ++ t3.asked g)) goals _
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
        have met2 : Met (bytes ++ (asked ++ t3.asked g)) vs2 := fun g hg v v' hv hv' => by
          rcases new g hg with same | mem
          · have hr := starts_getD vs2
            exact (hv _ hr).symm.trans ((congrArg _ same).trans (hv' _ hr))
          · exact met vs3 sound3 g (last2 g mem) v v' (hv.mono le3) (hv'.mono le3)
        obtain ⟨same, rest⟩ := Two.call_holds alike known both
          (fun g hg => met2 g (List.mem_append_right _ (List.mem_append_right _ hg)))
          (fun g hg => met2 g (List.mem_append_left _ hg))
          (conditions fun g hg => met2 g (List.mem_append_right _ (List.mem_append_left _ hg))).1
          (conditions fun g hg => met2 g (List.mem_append_right _ (List.mem_append_left _ hg))).2 called
        cases stands1 with
        | call =>
        cases stands2 with
        | call =>
        refine .call stops1 stops2 same fun returns s' t' answers => ?_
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
