/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Calls
import Matchmark.Prove.Memory

/-!
# Facts about the definitions for code that calls other functions

They show that the definitions in `Matchmark/Trusted/Calls.lean` fit together:

* `Claim.not_different_of_equivalent`: no claim can get both verdicts.
* `Claim.not_different_of_same_code`: the same code on both sides, at the same addresses, is never `Different`.
* `Function.Alike.answers`: there is always something that a named function can answer. So a run that goes on
  "for all answers" goes on.
* `Claim.Equivalent.meets`: what the answer `equivalent` says about runs in which the named functions run too.

`Side.stops_at_call` and `Side.stops_at_exit` follow a run by evaluation, when all values at its start are known.
`stops_plain`, `stops_store`, `stops_load`, `stops_call` and `stops_ret` follow it one instruction at a time when
they are not.
-/

namespace Matchmark.Calls

open RV32 Prove

theorem byte_of_has {g : Region} {a : Word} (h : g.Has a 1) : ∃ n < g.size, a = g.base + .ofNat 32 n := by
  refine ⟨(a - g.base).toNat, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem Partners.mono {memory memory' : List Memory} {S T : Stack} {r q : Regs} {a b : Word}
    (h : ∀ p ∈ memory, p ∈ memory') (hab : Partners memory S T r q a b) : Partners memory' S T r q a b := by
  cases hab with
  | part hp hn => exact .part (h _ hp) hn
  | outside left right => exact .outside left right

/-- What differs for sure is not the same for all answers. -/
theorem Claim.Differ.not_same {c : Claim} {S : Stack} {s₀ : State} {p q : Point} (h : c.Differ S s₀ p q) :
    ¬ c.Same S S s₀ s₀ p q := by
  induction h with
  | exit left right _ _ differ =>
    intro same
    cases same with
    | call left' => cases left.unique left'
    | exit left' right' backLeft backRight answers =>
      cases left.unique left'
      cases right.unique right'
      rcases differ with h | ⟨i, hi, h⟩ | ⟨address, h, ⟨out, _⟩ | ⟨p, hp, has, use⟩⟩
      · exact h (backLeft.trans backRight.symm)
      · by_cases result : i ∈ c.function.results
        · exact h (answers.results i result)
        · have stays := hi.resolve_right result
          exact h ((answers.left.registers i stays result).trans (answers.right.registers i stays result).symm)
      · exact h (answers.bytes _ _ (.outside out out))
      · obtain ⟨n, hn, rfl⟩ := byte_of_has has
        exact h (answers.bytes _ _ (.part (List.mem_filter.2 ⟨hp, decide_eq_true use⟩) hn))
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
      rcases differ with ⟨i, hi, h⟩ | ⟨p, hp, use, n, hn, h⟩
      · exact h (alike.registers i (.inl hi))
      · exact h (alike.bytes _ _ (.part (List.mem_filter.2 ⟨hp, decide_eq_true use⟩) hn))
  | later left right _ returns answers _ _ _ ih =>
    intro same
    cases same with
    | exit left' => cases left.unique left'
    | call left' right' _ rest =>
      cases left.unique left'
      cases right.unique right'
      exact ih (rest returns _ _ answers)

/-- A call that counts looks the same on both sides when both begin in the same state, on the same stack. -/
theorem Function.Ready.alike {f : Function} {S : Stack} {s : State} (h : f.Ready S s.regs) : f.Alike S S s s where
  left := h
  right := h
  registers _ _ := rfl
  bytes a b hab := by cases hab <;> rfl
  shape a b a' b' hab hab' := by cases hab <;> cases hab' <;> exact Iff.rfl

/-- Two calls on one stack look the same to a function if they differ only in registers that it does not use. -/
theorem Function.Ready.alike_of_same {f : Function} {S : Stack} {s t : State} (left : f.Ready S s.regs)
    (right : f.Ready S t.regs) (registers : ∀ i, i ∈ f.args ∨ i ∈ f.mayRead ∨ i = 3#5 ∨ i = 4#5 →
      read s.regs i = read t.regs i) (parts : ∀ p ∈ f.memory, read s.regs p.reg = read t.regs p.reg)
    (memory : s.mem = t.mem) : f.Alike S S s t := by
  have same {memory a b} (sub : ∀ p ∈ memory, p ∈ f.memory) (hab : Partners memory S S s.regs t.regs a b) :
      a = b := by
    cases hab with
    | outside => rfl
    | part hp => exact congrArg (· + _ + _) (parts _ (sub _ hp))
  refine ⟨left, right, registers, fun a b hab => ?_, fun a b a' b' hab hab' => ?_⟩
  · rw [same (fun _ hp => (List.mem_filter.1 hp).1) hab, memory]
  · rw [same (fun _ hp => hp) hab, same (fun _ hp => hp) hab']

/-- Such a call can end on both sides in states that have the same memory again. -/
theorem Function.Alike.answers_of_same {f : Function} {S : Stack} {s t s' t' : State} (left : f.Keeps S s s')
    (right : f.Keeps S t t') (parts : ∀ p ∈ f.memory, read s.regs p.reg = read t.regs p.reg)
    (results : ∀ i ∈ f.results, read s'.regs i = read t'.regs i) (memory : s'.mem = t'.mem) :
    f.Answers S S s t s' t' := by
  refine ⟨left, right, results, fun a b hab => ?_⟩
  rw [memory]
  cases hab with
  | outside => rfl
  | @part p hp n =>
    have base : (p.region s.regs).base = (p.region t.regs).base :=
      congrArg (· + p.offset) (parts p (List.mem_filter.1 hp).1)
    rw [base]

/-- No claim can get both verdicts. -/
theorem Claim.not_different_of_equivalent {c : Claim} (h : c.Equivalent) : ¬ c.Different := by
  rintro ⟨S, s, ready, differ⟩
  exact differ.not_same (h.sameResult S S s s ready.alike)

theorem has_byte {g : Region} {n : Nat} (hn : n < g.size) : g.Has (g.base + .ofNat 32 n) 1 := by
  have small : (g.base + BitVec.ofNat 32 n - g.base).toNat ≤ n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_le ..
  exact Nat.le_trans (Nat.succ_le_succ small) hn

/-- Where a run is after at most so many instructions. A call of a function that is only named stops it. -/
def Side.follow (side : Side) : Nat → Point → Point
  | n + 1, .at pc back s => side.follow n (side.next pc back s)
  | _, p => p

/-- Whether a run stops here, because this is a call or the end. -/
def Point.stops : Point → Bool
  | .call .. | .exit _ => true
  | _ => false

theorem Side.stops_of_follow {side : Side} {x : Point} (ends : x.stops = true) :
    ∀ {n : Nat} {p : Point}, side.follow n p = x → side.Stops p x
  | 0, .at .., h | 0, .stuck, h | _ + 1, .stuck, h => by cases h; cases ends
  | 0, .call .., h | _ + 1, .call .., h => by cases h; exact .call
  | 0, .exit _, h | _ + 1, .exit _, h => by cases h; exact .exit
  | _ + 1, .at .., h => .next (Side.stops_of_follow ends h)

/-- The registers and the memory of a run at this point -/
def Point.state : Point → State
  | .at _ _ s | .call _ _ s => s
  | .exit e => ⟨e.regs, e.mem⟩
  | .stuck => ⟨fun _ => 0#32, fun _ => 0#8⟩

/-- The addresses to which the open calls return -/
def Point.back : Point → List Word
  | .at _ back _ | .call _ back _ => back
  | _ => []

/-- The address to which the function that is compared returned, if this is the end -/
def Point.target : Point → Option Word
  | .exit e => some e.target
  | _ => none

/-- Follows a run up to a call. -/
theorem Side.stops_at_call {side : Side} {p : Point} (n : Nat) {f : Function}
    (h : (side.follow n p).called = some f) :
    side.Stops p (.call f (side.follow n p).back (side.follow n p).state) := by
  refine Side.stops_of_follow rfl (n := n) ?_
  cases e : side.follow n p <;> rw [e] at h <;> cases h
  rfl

/-- Follows a run up to its end. -/
theorem Side.stops_at_exit {side : Side} {p : Point} (n : Nat) {target : Word}
    (h : (side.follow n p).target = some target) :
    side.Stops p (.exit ⟨target, (side.follow n p).state.regs, (side.follow n p).state.mem⟩) := by
  refine Side.stops_of_follow rfl (n := n) ?_
  cases e : side.follow n p <;> rw [e] at h <;> cases h
  rfl

instance (S : Stack) (a : Word) : Decidable (S.Has a) := inferInstanceAs (Decidable (_ ∧ _))

instance (S : Stack) (r : Regs) (a : Word) : Decidable (S.Free r a) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether the description covers a call can be tried out, byte by byte. -/
instance (f : Function) (S : Stack) (r : Regs) : Decidable (f.Ready S r) :=
  decidable_of_iff ((read r 2#5).toNat % 16 = 0 ∧ S.low + f.stack ≤ (read r 2#5).toNat ∧
      (read r 2#5).toNat ≤ S.high ∧ (∀ p ∈ f.memory, ∀ n < p.size, ¬ S.Free r ((p.region r).base + .ofNat 32 n)) ∧
      (∀ p ∈ f.memory, p.reg = 2#5 → ∀ n < p.size, S.Has ((p.region r).base + .ofNat 32 n)) ∧
      ∀ cond ∈ f.assume, cond.Holds r)
    ⟨fun ⟨aligned, room, inside, memory, arguments, assume⟩ => ⟨aligned, room, inside, fun p hp a has => by
        obtain ⟨n, hn, rfl⟩ := byte_of_has has
        exact memory p hp n hn, fun p hp sp a has => by
        obtain ⟨n, hn, rfl⟩ := byte_of_has has
        exact arguments p hp sp n hn, assume⟩,
      fun h => ⟨h.aligned, h.room, h.inside, fun p hp n hn => h.memory p hp _ (has_byte hn),
        fun p hp sp n hn => h.arguments p hp sp _ (has_byte hn), h.assume⟩⟩

/-- Whatever a function gets, there is something that it can answer. -/
theorem Function.Alike.answers {f : Function} {S T : Stack} {s t : State} (h : f.Alike S T s t) :
    ∃ s' t', f.Answers S T s t s' t' := by
  let clear (r : Regs) : Regs := fun i => if i ∈ f.results then 0#32 else r i
  have stays (r : Regs) (i : Reg) (hi : i ∉ f.results) : RV32.read (clear r) i = RV32.read r i := by
    unfold RV32.read
    rw [show clear r i = r i from ite_eq_right hi]
  have cleared (r : Regs) (i : Reg) (hi : i ∈ f.results) : RV32.read (clear r) i = 0#32 := by
    unfold RV32.read
    rw [show clear r i = 0#32 from ite_eq_left hi, ite_self]
  let fills := f.memory.filter (·.use = .fill)
  have all {use : Memory → Bool} {a b : Word} (hab : Partners (f.memory.filter use) S T s.regs t.regs a b) :
      Partners f.memory S T s.regs t.regs a b := hab.mono fun _ hp => (List.mem_filter.1 hp).1
  let filled (b : Word) : BitVec 8 :=
    @dite _ (∃ a, Partners fills S T s.regs t.regs a b) (Classical.propDecidable _) (fun e => s.mem e.choose)
      fun _ => t.mem b
  refine ⟨⟨clear s.regs, s.mem⟩, ⟨clear t.regs, filled⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i _ hi => stays _ i hi, fun _ _ _ _ => rfl⟩
  · refine ⟨fun i _ hi => stays _ i hi, fun b inside _ only => dite_eq_right ?_⟩
    rintro ⟨a, hab⟩
    cases hab with
    | outside _ right => exact right inside
    | part hp hn =>
      obtain ⟨hp, use⟩ := List.mem_filter.1 hp
      cases (only _ hp (has_byte hn)).symm.trans (of_decide_eq_true use)
  · intro i hi
    exact (cleared _ i hi).trans (cleared _ i hi).symm
  · intro a b hab
    change s.mem a = filled b
    by_cases e : ∃ a, Partners fills S T s.regs t.regs a b
    · rw [show filled b = s.mem e.choose from dite_eq_left e]
      rw [(h.shape _ _ _ _ (all hab) (all e.choose_spec)).2 rfl]
    · rw [show filled b = t.mem b from dite_eq_right e]
      refine h.bytes a b ?_
      cases hab with
      | outside left right => exact .outside left right
      | @part p hp n hn =>
        have inMemory := (List.mem_filter.1 hp).1
        have reads : p.use ≠ .fill := fun use =>
          e ⟨_, .part (List.mem_filter.2 ⟨inMemory, decide_eq_true use⟩) hn⟩
        exact .part (List.mem_filter.2 ⟨inMemory, decide_eq_true reads⟩) hn

/-! ## The same code on both sides -/

/-- Two states that code cannot tell apart. Register 0 is read as zero, whatever it holds. -/
structure Like (s t : State) : Prop where
  regs : ∀ i, read s.regs i = read t.regs i
  mem : s.mem = t.mem

/-- Two points that code cannot tell apart -/
inductive LikePoint : Point → Point → Prop
  | at {pc : Word} {back : List Word} {s t : State} : Like s t → LikePoint (.at pc back s) (.at pc back t)
  | call {f : Function} {back : List Word} {s t : State} : Like s t → LikePoint (.call f back s) (.call f back t)
  | exit {target : Word} {s t : State} :
      Like s t → LikePoint (.exit ⟨target, s.regs, s.mem⟩) (.exit ⟨target, t.regs, t.mem⟩)
  | stuck : LikePoint .stuck .stuck

theorem Like.write {r q : Regs} {m : Mem} (h : Like ⟨r, m⟩ ⟨q, m⟩) (i : Reg) (v : Word) :
    Like ⟨write r i v, m⟩ ⟨write q i v, m⟩ := by
  refine ⟨fun j => ?_, rfl⟩
  have same := h.regs j
  by_cases zero : j = 0#5
  · simp only [RV32.read, zero, ite_true]
  · simp only [RV32.read, zero, ite_false, RV32.write] at same ⊢
    split
    · rfl
    · exact same

theorem Side.goTo_like (side : Side) (pc : Word) (back : List Word) {s t : State} (h : Like s t) :
    LikePoint (side.goTo pc back s) (side.goTo pc back t) := by
  unfold Side.goTo
  split
  · exact .call h
  · exact .at h

theorem Side.comeBack_like (side : Side) (ra : Word) (back : List Word) {s t : State} (h : Like s t) :
    LikePoint (side.comeBack ra back s) (side.comeBack ra back t) := by
  cases back with
  | nil => exact .exit h
  | cons latest rest =>
    unfold Side.comeBack
    dsimp only
    split
    · exact side.goTo_like latest rest h
    · exact .stuck

theorem Side.next_like (side : Side) (pc : Word) (back : List Word) {s t : State} (h : Like s t) :
    LikePoint (side.next pc back s) (side.next pc back t) := by
  obtain ⟨r, m⟩ := s
  obtain ⟨q, m'⟩ := t
  obtain rfl : m = m' := h.mem
  have same : ∀ i, read q i = read r i := fun i => (h.regs i).symm
  unfold Side.next
  cases fetch side.code pc with
  | none => exact .stuck
  | some i =>
    dsimp only
    cases callOffset i with
    | some offset => exact side.goTo_like _ _ (h.write _ _)
    | none =>
      cases decoded : i.decode with
      | none => simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded]; exact .stuck
      | some instr =>
        cases instr with
        | branch c a b offset => simp only [same]; exact side.goTo_like _ _ h
        | jump offset => exact side.goTo_like _ _ h
        | ret => simp only [same]; exact side.comeBack_like _ _ h
        | reg op rd a b =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded, exec, same]
          exact side.goTo_like _ _ (h.write _ _)
        | imm op rd a value =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded, exec, same]
          exact side.goTo_like _ _ (h.write _ _)
        | lui rd value =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded, exec]
          exact side.goTo_like _ _ (h.write _ _)
        | load op rd a offset =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded, same]
          cases allowed side.memory (RV32.read r a + offset) op.size false with
          | true => exact side.goTo_like _ _ (h.write _ _)
          | false => exact .stuck
        | store op a b offset =>
          simp only [step, List.getElem?_cons_zero, Option.bind_some, decoded, same]
          cases allowed side.memory (RV32.read r a + offset) op.size true with
          | true => exact side.goTo_like _ _ ⟨h.regs, rfl⟩
          | false => exact .stuck

theorem Side.Stops.like {side : Side} {p q x : Point} (h : side.Stops p x) (pq : LikePoint p q) :
    ∃ y, side.Stops q y ∧ LikePoint x y := by
  induction h generalizing q with
  | call => cases pq with | call h => exact ⟨_, .call, .call h⟩
  | exit => cases pq with | exit h => exact ⟨_, .exit, .exit h⟩
  | next _ ih =>
    cases pq with
    | «at» h =>
      obtain ⟨y, hy, xy⟩ := ih (side.next_like _ _ h)
      exact ⟨y, .next hy, xy⟩

/-- After a call in states that are alike, with an answer that `Differ` allows, the states are alike again. -/
theorem Function.Answers.like {f : Function} {S : Stack} {s t s' t' : State} (answers : f.Answers S S s t s' t')
    (like : Like s t) (registers : ∀ i, i ∉ kept → read s'.regs i = read t'.regs i)
    (leftovers : ∀ a, f.Leftover S s.regs a → f.Leftover S t.regs a → s'.mem a = t'.mem a) : Like s' t' := by
  have region (p : Memory) : p.region t.regs = p.region s.regs := by simp only [Memory.region, like.regs]
  have free (a : Word) : S.Free t.regs a ↔ S.Free s.regs a := by simp only [Stack.Free, like.regs]
  refine ⟨fun i => ?_, funext fun a => ?_⟩
  · by_cases stays : i ∈ kept
    · by_cases result : i ∈ f.results
      · exact answers.results i result
      · exact (answers.left.registers i stays result).trans
          ((like.regs i).trans (answers.right.registers i stays result).symm)
    · exact registers i stays
  · by_cases inside : S.Has a
    · by_cases counts : ∃ p ∈ f.memory, (p.region s.regs).Has a 1 ∧ p.use ≠ .scratch
      · obtain ⟨p, hp, has, use⟩ := counts
        obtain ⟨n, hn, rfl⟩ := byte_of_has has
        have same := answers.bytes _ _ (.part (List.mem_filter.2 ⟨hp, decide_eq_true use⟩) hn)
        rwa [region] at same
      · have scratch : ∀ p ∈ f.memory, (p.region s.regs).Has a 1 → p.use = .scratch := fun p hp has =>
          Decidable.byContradiction fun use => counts ⟨p, hp, has, use⟩
        by_cases left : S.Free s.regs a ∨ ∃ p ∈ f.memory, (p.region s.regs).Has a 1
        · exact leftovers a ⟨left, scratch⟩ (by simpa only [Function.Leftover, region, free] using ⟨left, scratch⟩)
        · have none (p : Memory) (hp : p ∈ f.memory) : ¬ (p.region s.regs).Has a 1 := fun has =>
            left (.inr ⟨p, hp, has⟩)
          have l := answers.left.bytes a inside (fun h => left (.inl h)) fun p hp has => absurd has (none p hp)
          have r := answers.right.bytes a inside (fun h => left (.inl ((free a).1 h))) fun p hp has =>
            absurd (region p ▸ has) (none p hp)
          exact l.trans ((congrFun like.mem a).trans r.symm)
    · exact answers.bytes a a (.outside inside inside)

theorem Claim.Differ.not_like {c : Claim} {S : Stack} {s₀ : State} {p q : Point} (h : c.Differ S s₀ p q)
    (sides : c.rightSide s₀.regs = c.leftSide s₀.regs) : ¬ LikePoint p q := by
  induction h with
  | exit left right _ _ differ =>
    intro pq
    obtain ⟨y, hy, xy⟩ := left.like pq
    cases (sides ▸ right).unique hy
    cases xy with
    | exit like =>
      rcases differ with h | ⟨i, _, h⟩ | ⟨a, h, _⟩
      · exact h rfl
      · exact h (like.regs i)
      · exact h (congrFun like.mem a)
  | event left right _ _ differ =>
    intro pq
    obtain ⟨y, hy, xy⟩ := left.like pq
    cases (sides ▸ right).unique hy
    cases xy <;> exact differ rfl
  | arguments left right _ _ differ =>
    intro pq
    obtain ⟨y, hy, xy⟩ := left.like pq
    cases (sides ▸ right).unique hy
    cases xy with
    | call like =>
      rcases differ with ⟨i, _, h⟩ | ⟨p, _, _, n, _, h⟩
      · exact h (like.regs i)
      · exact h (by simp only [Memory.region, like.regs, like.mem])
  | later left right _ _ answers registers leftovers _ ih =>
    intro pq
    obtain ⟨y, hy, xy⟩ := left.like pq
    cases (sides ▸ right).unique hy
    cases xy with
    | call like =>
      refine ih ?_
      rw [sides, like.regs]
      exact Side.comeBack_like _ _ _ (answers.like like registers leftovers)

/-- The same code is never `Different` from itself. -/
theorem Claim.not_different_of_same_code {c : Claim} (code : c.right = c.left)
    (start : c.function.right = c.function.left) (named : ∀ f ∈ c.calls, f.right = f.left) : ¬ c.Different := by
  intro ⟨S, s, _, h⟩
  refine h.not_like ?_ (start ▸ .at ⟨fun _ => rfl, rfl⟩)
  simp only [Claim.rightSide, Claim.leftSide, code]
  rw [List.map_congr_left fun f hf => by rw [named f hf]]

/-! ## Runs in which the named functions run too -/

/--
From this point the run ends with `e` when the named functions do what `world` says: `world f s s'` means that `f`,
called in the state `s`, can return in the state `s'`.
-/
inductive Side.Ends (side : Side) (world : Function → State → State → Prop) (e : Exit) : Point → Prop
  | exit {p : Point} (stops : side.Stops p (.exit e)) : side.Ends world e p
  | call {p : Point} {f : Function} {back : List Word} {s s' : State} (stops : side.Stops p (.call f back s))
      (returns : world f s s') (rest : side.Ends world e (side.comeBack (RV32.read s.regs 1#5) back s')) :
      side.Ends world e p

/--
The condition on a function that is only named, when `left s s'` means that the code on the left, called in the state
`s`, can return in the state `s'`, and `right` means the same for the code on the right: called in states that are
alike, both return, with answers that fit together.
-/
def Function.Meets (f : Function) (left right : State → State → Prop) : Prop :=
  ∀ S T s t, f.Alike S T s t →
    (∃ s', left s s') ∧ (∃ t', right t t') ∧ ∀ s' t', left s s' → right t t' → f.Answers S T s t s' t'

/-- The function that is compared, called in the state `s`, can return to its caller in the state `s'`, on the left -/
def Claim.leftRun (c : Claim) (world : Function → State → State → Prop) (s s' : State) : Prop :=
  (c.leftSide s.regs).Ends world ⟨RV32.read s.regs 1#5 &&& 0xfffffffe#32, s'.regs, s'.mem⟩ (.at c.function.left [] s)

/-- and on the right. -/
def Claim.rightRun (c : Claim) (world : Function → State → State → Prop) (s s' : State) : Prop :=
  (c.rightSide s.regs).Ends world ⟨RV32.read s.regs 1#5 &&& 0xfffffffe#32, s'.regs, s'.mem⟩ (.at c.function.right [] s)

theorem Side.goTo_call {side : Side} {pc : Word} {back back' : List Word} {s s' : State} {f : Function}
    (h : side.goTo pc back s = .call f back' s') : ∃ a, (a, f) ∈ side.named := by
  unfold Side.goTo at h
  split at h
  · next found => cases h; exact ⟨_, List.mem_of_find?_eq_some found⟩
  · cases h

theorem Side.comeBack_call {side : Side} {ra : Word} {back back' : List Word} {s s' : State} {f : Function}
    (h : side.comeBack ra back s = .call f back' s') : ∃ a, (a, f) ∈ side.named := by
  unfold Side.comeBack at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact side.goTo_call h
    · cases h

theorem Side.next_call {side : Side} {pc : Word} {back back' : List Word} {s s' : State} {f : Function}
    (h : side.next pc back s = .call f back' s') : ∃ a, (a, f) ∈ side.named := by
  unfold Side.next at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact side.goTo_call h
    · exact side.goTo_call h
    · exact side.goTo_call h
    · exact side.comeBack_call h
    · split at h
      · exact side.goTo_call h
      · cases h

theorem Side.Stops.known {side : Side} {p x : Point} (h : side.Stops p x)
    (first : ∀ f back s, p = .call f back s → ∃ a, (a, f) ∈ side.named) :
    ∀ f back s, x = .call f back s → ∃ a, (a, f) ∈ side.named := by
  induction h with
  | call => exact first
  | exit => exact first
  | next _ ih => exact ih fun _ _ _ h => side.next_call h

theorem Claim.Same.ends {c : Claim} {S T : Stack} {s₀ t₀ : State} {left right : Function → State → State → Prop}
    (named : ∀ f ∈ c.calls, f.returns = true ∧ f.Meets (left f) (right f)) {p q : Point} (h : c.Same S T s₀ t₀ p q)
    (first : ∀ f back s, p = .call f back s → ∃ a, (a, f) ∈ (c.leftSide s₀.regs).named) :
    (∃ a, (c.leftSide s₀.regs).Ends left a p) ∧ (∃ b, (c.rightSide t₀.regs).Ends right b q) ∧
      ∀ a b, (c.leftSide s₀.regs).Ends left a p → (c.rightSide t₀.regs).Ends right b q →
        a.target = RV32.read s₀.regs 1#5 &&& 0xfffffffe#32 ∧ b.target = RV32.read t₀.regs 1#5 &&& 0xfffffffe#32 ∧
          c.function.Answers S T s₀ t₀ ⟨a.regs, a.mem⟩ ⟨b.regs, b.mem⟩ := by
  induction h with
  | exit stopsLeft stopsRight backLeft backRight answers =>
    refine ⟨⟨_, .exit stopsLeft⟩, ⟨_, .exit stopsRight⟩, fun a b ha hb => ?_⟩
    cases ha with
    | call stops => cases stops.unique stopsLeft
    | exit stops =>
      cases hb with
      | call stops => cases stops.unique stopsRight
      | exit stops' =>
        cases stops.unique stopsLeft
        cases stops'.unique stopsRight
        exact ⟨backLeft, backRight, answers⟩
  | @call p q f back back' s t stopsLeft stopsRight alike _ ih =>
    have known : f ∈ c.calls := by
      obtain ⟨a, ha⟩ := stopsLeft.known first f back s rfl
      obtain ⟨g, hg, h⟩ := List.mem_map.1 ha
      cases h
      exact hg
    obtain ⟨returns, meets⟩ := named f known
    obtain ⟨⟨s', hs⟩, ⟨t', ht⟩, answers⟩ := meets S T s t alike
    have after (s' t' : State) (hs : left f s s') (ht : right f t t') :=
      ih returns s' t' (answers s' t' hs ht) fun _ _ _ h => Side.comeBack_call h
    refine ⟨?_, ?_, fun a b ha hb => ?_⟩
    · obtain ⟨a, ha⟩ := (after s' t' hs ht).1
      exact ⟨a, .call stopsLeft hs ha⟩
    · obtain ⟨b, hb⟩ := (after s' t' hs ht).2.1
      exact ⟨b, .call stopsRight ht hb⟩
    · cases ha with
      | exit stops => cases stops.unique stopsLeft
      | call stops hs restLeft =>
        cases hb with
        | exit stops => cases stops.unique stopsRight
        | call stops' ht restRight =>
          cases stops.unique stopsLeft
          cases stops'.unique stopsRight
          exact (after _ _ hs ht).2.2 a b restLeft restRight

/--
What an answer `equivalent` says about the programs. If each named function meets its condition on the two sides, then
the function that is compared meets the same condition. So an answer about a function is what the answers about its
callers need to know of it.
-/
theorem Claim.Equivalent.meets {c : Claim} (h : c.Equivalent) {left right : Function → State → State → Prop}
    (named : ∀ f ∈ c.calls, f.returns = true ∧ f.Meets (left f) (right f)) :
    c.function.Meets (c.leftRun left) (c.rightRun right) := by
  intro S T s t alike
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, all⟩ := (h.sameResult S T s t alike).ends named (by rintro _ _ _ ⟨⟩)
  obtain ⟨backLeft, backRight, _⟩ := all a b ha hb
  refine ⟨⟨⟨a.regs, a.mem⟩, ?_⟩, ⟨⟨b.regs, b.mem⟩, ?_⟩, fun s' t' hs ht => (all _ _ hs ht).2.2⟩
  · unfold Claim.leftRun; rw [← backLeft]; exact ha
  · unfold Claim.rightRun; rw [← backRight]; exact hb

/-- Instructions that only calculate. -/
def calculates : Instr → Bool
  | .reg .. | .imm .. | .lui .. => true
  | _ => false

section Steps

/-! Single steps, for following a run whose values at the start are not all known. -/

variable {side : Side} {pc pc' : Word} {back : List Word} {s : State} {p : Point} {w : Word}

/-- One instruction that calculates, and then the rest. -/
theorem stops_plain (i : Instr) (fetched : fetch side.code pc = some (.word w))
    (here : callOffset (.word w) = none) (decoded : decode w = some i) (only : calculates i = true)
    (there : ∀ s, side.goTo (pc + 4#32) back s = .at pc' back s)
    (rest : side.Stops (.at pc' back ⟨exec s.regs i, s.mem⟩) p) : side.Stops (.at pc back s) p := by
  refine .next ?_
  rw [← there] at rest
  unfold Side.next
  rw [fetched]
  cases i <;> first | (cases only; done) | simpa [here, Encoded.decode, decoded, step, Encoded.size] using rest

/-- One store, and then the rest. -/
theorem stops_store {op : Store} {base source : Reg} {offset : Word}
    (fetched : fetch side.code pc = some (.word w)) (here : callOffset (.word w) = none)
    (decoded : decode w = some (.store op base source offset))
    (there : ∀ s, side.goTo (pc + 4#32) back s = .at pc' back s)
    (ok : allowed side.memory (RV32.read s.regs base + offset) op.size true = true)
    (rest : side.Stops (.at pc' back
      ⟨s.regs, writeMem s.mem (RV32.read s.regs base + offset) (RV32.read s.regs source) op.size⟩) p) :
    side.Stops (.at pc back s) p := by
  refine .next ?_
  rw [← there] at rest
  unfold Side.next
  rw [fetched]
  simpa [here, Encoded.decode, decoded, step, ok, Encoded.size] using rest

/-- One load, and then the rest. -/
theorem stops_load {op : Load} {base rd : Reg} {offset : Word}
    (fetched : fetch side.code pc = some (.word w)) (here : callOffset (.word w) = none)
    (decoded : decode w = some (.load op rd base offset))
    (there : ∀ s, side.goTo (pc + 4#32) back s = .at pc' back s)
    (ok : allowed side.memory (RV32.read s.regs base + offset) op.size false = true)
    (rest : side.Stops (.at pc' back
      ⟨write s.regs rd (op.extend (readMem s.mem (RV32.read s.regs base + offset) op.size)), s.mem⟩) p) :
    side.Stops (.at pc back s) p := by
  refine .next ?_
  rw [← there] at rest
  unfold Side.next
  rw [fetched]
  simpa [here, Encoded.decode, decoded, step, ok, Encoded.size] using rest

/-- The call of a function that is only named. -/
theorem stops_call {offset : Word} {f : Function} (fetched : fetch side.code pc = some (.word w))
    (here : callOffset (.word w) = some offset)
    (there : ∀ s, side.goTo (pc + offset) [pc + 4#32] s = .call f [pc'] s) :
    side.Stops (.at pc [] s) (.call f [pc'] ⟨write s.regs 1#5 (pc + 4#32), s.mem⟩) := by
  refine .next ?_
  unfold Side.next
  rw [fetched]
  simpa [here, Encoded.size, there] using Side.Stops.call

/-- A return, which ends the run. -/
theorem stops_ret (fetched : fetch side.code pc = some (.word w)) (here : callOffset (.word w) = none)
    (decoded : decode w = some .ret) :
    side.Stops (.at pc [] s) (.exit ⟨RV32.read s.regs 1#5 &&& 0xfffffffe#32, s.regs, s.mem⟩) := by
  refine .next ?_
  unfold Side.next
  rw [fetched]
  simpa [here, Encoded.decode, decoded, Side.comeBack] using Side.Stops.exit

end Steps

end Matchmark.Calls
