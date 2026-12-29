/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.CallWalk
import Matchmark.Prove.Sat.Check

/-!
# Equivalence of code with calls

`callProblem` turns a claim with calls into one problem for the solver, and `equivalent_of_calls` says what a
contradiction in it means. The kernel evaluates the walk along both sides itself, so a proof only names how far it goes
and which ways no run takes, and brings the steps of the solver.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/--
Both sides at the start. The registers that hold the same on both sides are in the rows with their own numbers. The
others are there too on the left, and 32 rows behind on the right. The conditions hold on both sides. The bytes that
the function may read are the same on both sides.
-/
def begin (f : Function) : Two :=
  let rows (shift : Nat) : Rows := .of ((List.range 32).map (startRow f shift))
  let left := start 64 f.assume
  let both := conditions f.assume { left with row := rows 32 }
  { own := ⟨0, rows 0, []⟩
    other := ⟨32, rows 32, []⟩
    rows :=
      { places := [], next := both.next, families := both.families, known := both.known, results := both.results
        sums := both.sums, facts := .empty }
    ties := (f.memory.filter (·.use ≠ .fill)).map fun p =>
      ⟨keyOf p.reg.toNat p.offset, keyOf p.reg.toNat p.offset, p.size⟩ }

/-- What contradicts itself if the two sides do the same. -/
def callProblem (c : Calls.Claim) (n events : Nat) (plan : List Follow) : Option Problem :=
  bif c.function.memory.all fun p => p.reg.toNat.beq 2 || shared c.function p.reg.toNat then
    (walk c n events false (.at c.function.left []) (.at c.function.right []) (begin c.function) {} [] plan).bind
      fun ⟨goals, s, _⟩ =>
      bif goals.all fun g => g.1.blt s.next && g.2.blt s.next then
        some (compare goals.length (fun _ => true) [] (fun i => (goals.getD i (0, 0)).1)
          (fun i => (goals.getD i (0, 0)).2) s.next s.families s.known)
      else none
  else none

variable {f : Function} {S T : Stack} {s₀ t₀ : RV32.State}

theorem startRow_holds {vs : List Word} (same : ∀ i, shared f i.toNat = true → read s₀.regs i = read t₀.regs i)
    (left : ∀ i : Reg, Puts vs i.toNat (read s₀.regs i)) (right : ∀ i : Reg, Puts vs (32 + i.toNat) (read t₀.regs i))
    (i : Reg) : Puts vs (startRow f 0 i.toNat) (read s₀.regs i) ∧ Puts vs (startRow f 32 i.toNat) (read t₀.regs i) := by
  unfold startRow
  cases both : shared f i.toNat with
  | true => exact ⟨left i, same i both ▸ left i⟩
  | false => exact ⟨by rw [Bool.cond_false, Nat.zero_add]; exact left i, right i⟩

theorem begin_holds (alike : f.Alike S T s₀ t₀) :
    ∃ vs, (begin f).Between f S T s₀ t₀ vs s₀ t₀ := by
  have same (i : Reg) (h : shared f i.toNat = true) : read s₀.regs i = read t₀.regs i := alike.shared h
  let holds (i : Nat) : Word := if i < 32 then read s₀.regs (.ofNat 5 i) else read t₀.regs (.ofNat 5 (i - 32))
  have holdsLeft (i : Reg) : holds i.toNat = read s₀.regs i := by
    simp only [holds, ite_eq_left i.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have holdsRight (i : Reg) : holds (32 + i.toNat) = read t₀.regs i := by
    have : ¬ 32 + i.toNat < 32 := by omega
    simp only [holds, ite_eq_right this, Nat.add_sub_cancel_left, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨first, next, places, fits⟩ := start_rows (width := 64) (bytes := []) (given := []) (holds := holds)
    alike.left.assume (by decide) holdsLeft (fun _ h => nomatch h) (fun _ h => nomatch h)
  have start := startRow_holds (f := f) same
    (fun i => holdsLeft i ▸ places i.toNat (by have := i.isLt; omega))
    (fun i => holdsRight i ▸ places (32 + i.toNat) (by have := i.isLt; omega))
  have row (shift : Nat) (i : Reg) :
      Rows.of ((List.range 32).map (startRow f shift)) i.toNat = startRow f shift i.toNat := by
    have : i.toNat < 32 := i.isLt
    simp [Rows.of_apply, List.getD, this]
  let vs := first ++ conditionRows f.assume t₀.regs
  have le : first <+: vs := List.prefix_append ..
  have both (rows : Nat → Word) (hr : Starts vs rows) := conditions_fits (assume := f.assume) (r := t₀.regs)
    (rows := rows) (s := { Sat.start 64 f.assume with row := .of ((List.range 32).map (startRow f 32)) })
    ⟨fun i => by
        change rows (Rows.of ((List.range 32).map (startRow f 32)) i.toNat) = _
        rw [row]; exact (start i).2 rows (hr.of_prefix le),
      (fits rows (hr.of_prefix le)).families, (fits rows (hr.of_prefix le)).known,
      (fits rows (hr.of_prefix le)).results, (fits rows (hr.of_prefix le)).sums⟩
    alike.right.assume fun j hj => by
      change rows ((Sat.start 64 f.assume).next + j) = _
      rw [next]; exact hr.behind hj
  refine ⟨vs, ⟨⟨?_, fun rows hr => (both rows hr).1.families, fun rows hr => (both rows hr).1.known,
    fun rows hr => (both rows hr).1.results,
    fun rows hr => (both rows hr).1.sums, by simp [begin], fun _ h => nomatch h⟩,
    ⟨⟨fun i => ?_, fun _ _ h => nomatch h⟩, fun i => (start i).1.mono le, fun _ h => nomatch h⟩,
    ⟨⟨fun i => ?_, fun _ _ h => nomatch h⟩, fun i => (start i).2.mono le, fun _ h => nomatch h⟩,
    fun a b tied _ _ => ?_, fun tie mem => ?_⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · rw [show (begin f).rows.next = _ from (both _ (starts_getD vs)).2]
    change (Sat.start 64 f.assume).next + _ = _
    rw [next, List.length_append]
  · change Puts vs (Rows.of ((List.range 32).map (startRow f 0)) i.toNat) _
    rw [row]; exact (start i).1.mono le
  · change Puts vs (Rows.of ((List.range 32).map (startRow f 32)) i.toNat) _
    rw [row]; exact (start i).2.mono le
  · cases tied with
    | outside l r => exact alike.bytes a a (.outside l r)
    | tie mem hj =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
      rw [keyAddress_keyOf, keyAddress_keyOf]
      exact alike.bytes _ _ (.part hp hj)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
    have here : Here f (keyOf p.reg.toNat p.offset) p.size := .inr ⟨p, (List.mem_filter.1 hp).1, inPart_keyOf p⟩
    exact ⟨here, here⟩

/-- A claim with calls is proved by a contradiction in its problem. -/
theorem equivalent_of_calls (c : Calls.Claim) (S : Stack) (input : RV32.State)
    (ready : c.function.Ready S input.regs) (n events : Nat) (plan : List Follow) (room : Nat)
    (last : Derived (clauses (callProblem c n events plan) room) (knownFalse (callProblem c n events plan)))
    (h : Nat.beq last.clause 0 = true) : c.Equivalent := by
  refine ⟨⟨S, S, input, input, ready.alike⟩, fun S T s₀ t₀ alike => ?_⟩
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  unfold callProblem at hp
  obtain ⟨known, hp⟩ := of_bif hp
  obtain ⟨⟨goals, s, _⟩, run, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨small, rfl⟩ := some_of_bif hp
  obtain ⟨vs, between⟩ := begin_holds alike
  have known := shared_holds (fun p hp => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 known p hp)).imp
    (fun h => BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)) id) alike
  refine (walk_shows alike known .at .at).1 List.prefix_rfl between (way := {}) (by constructor <;> intro _ h <;> cases h) run
    fun vs _ sound g mem v v' hv hv' => ?_
  have short (g : Nat × Nat) (mem : g ∈ goals) : g.1 < vs.length ∧ g.2 < vs.length := by
    have := List.all_eq_true.1 small g mem
    rw [← sound.next]
    simpa [Nat.blt_eq] using this
  have row {x : Nat} (hx : x < vs.length) : Puts vs x (vs.getD x 0#32) := fun rows hr => hr x hx
  obtain ⟨_, same⟩ := compare_same (va := fun i => vs.getD (goals.getD i (0, 0)).1 0#32)
    (vb := fun i => vs.getD (goals.getD i (0, 0)).2 0#32) contradiction sound.next sound.families sound.known
    (fun i hi => row (short _ (by simp [List.getD, hi])).1)
    (fun i hi => row (short _ (by simp [List.getD, hi])).2)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have same := same i hi rfl
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at same
  exact (hv.unique (row (short _ mem).1)).trans (same.trans ((row (short _ mem).2).unique hv'))

end Matchmark.Prove.Sat
