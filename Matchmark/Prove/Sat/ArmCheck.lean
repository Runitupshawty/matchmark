/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.ArmImage
import Matchmark.Prove.Sat.Check

/-!
# From a computed answer to a proof about an Arm claim

What `Check` does for RISC-V, for the images that `ArmImage` makes of Arm code. Both follow the code in the same way,
have the same rows and clauses, and compare the same at the end. The start differs, because a condition can also be
about one bit or a flag.

`bx` returns only if the lowest bit of its register is one. The image puts that register into `x1` before it returns.
So the clause for the comparison also says that this bit could be zero at the end of either side, and a proof is found
only if that is ruled out. `x1` always counts: with its lowest bit one on both sides, the two return addresses are the
same exactly when the two values of `x1` are.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat.Arm

open RV32 (Word)

/-- The conditions that `start` knows as well, on the registers with the same numbers. -/
def limits (assume : List Armv6M.Cond) : List Cond :=
  assume.filterMap fun
    | .eq reg value => some (.eq (place reg) value)
    | .below reg value => some (.below (place reg) value)
    | .bit .. | .flag .. => none

/-- One bit of a row is known. -/
def knownBit (row bit : Nat) (value : Bool) : Known :=
  if value then { row, ones := 1#32 <<< bit } else { row, zeros := 1#32 <<< bit }

/-- What the conditions about a bit or a flag say, if register `i` is in row `row i`. -/
def knownBits (row : Nat → Nat) (assume : List Armv6M.Cond) : List Known :=
  assume.filterMap fun
    | .bit reg index value => some (knownBit (row (place reg).toNat) index.val value)
    | .flag f value => some (knownBit (row (flagPlace f).toNat) (flagBit f) value)
    | .eq .. | .below .. => none

/-- The start: register `i` is in row `i`, with the flags in the rows from 17 on. -/
def start (assume : List Armv6M.Cond) : State :=
  let s := Sat.start 32 (limits assume)
  { s with known := knownBits s.row assume ++ s.known }

/-- The registers that count: `x1`, which gives the return address, those that may not differ and, if the claim
compares them, the flags. -/
def counts (c : Armv6M.Claim) (i : Nat) : Bool :=
  i == 1 || (2 ≤ i && i ≤ 16 && !c.mayDiffer.any fun reg => reg.val + 2 == i) ||
    (c.compareFlags && 17 ≤ i && i ≤ 20)

/-- There are only registers and no cells of memory. -/
def layout : Layout := { width := 32, slots := .empty }

/-- Both sides at their ends: the places behind the last instructions, all others, and what is known by then. -/
structure Sides where
  left : Place
  right : Place
  others : List Place
  last : Paths

/-- Follows the images of both sides, each by its plan. -/
def sides (c : Armv6M.Claim) (left right : Plan) : Option Sides :=
  match ArmImage.image c.left c.align c.compareFlags, ArmImage.image c.right c.align c.compareFlags with
  | some l, some r =>
    let s := start c.assume
    match side l.code layout left s .empty with
    | none => none
    | some a =>
      -- the right side starts with the same registers, and may use what the left side calculated
      match side r.code layout right (a.state s.row) a.facts with
      | none => none
      | some b =>
        match a.ended l.code, b.ended r.code with
        | some (p, lefts), some (q, rights) => some ⟨p, q, lefts ++ rights, b⟩
        | _, _ => none
  | _, _ => none

/-- The clauses for an Arm claim, with each side followed by its plan. They contradict each other if it holds. -/
def problem (c : Armv6M.Claim) (left right : Plan) : Option Problem :=
  match sides c left right with
  | none => none
  | some ⟨p, q, others, b⟩ =>
    some (compare 32 (counts c) (⟨p.row 1, 0, false⟩ :: ⟨q.row 1, 0, false⟩ :: others.map (·.guard))
      p.row q.row b.next b.families b.known)

/-! ## Why this is right -/

theorem knownBit_holds {rows : Nat → Word} {row bit : Nat} {value : Bool}
    (h : (rows row).getLsbD bit = value) : (knownBit row bit value).Holds rows := by
  have only {b : Nat} (hb : (1#32 <<< bit).getLsbD b = true) : b = bit := by
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hb
    omega
  intro b
  cases value
  · exact ⟨fun hb => only hb ▸ h, fun hb => by simp [knownBit] at hb⟩
  · exact ⟨fun hb => by simp [knownBit] at hb, fun hb => only hb ▸ h⟩

theorem start_rows {assume : List Armv6M.Cond} {s : Armv6M.State} (hs : ∀ cond ∈ assume, cond.Holds s) :
    ∃ vs, (start assume).next = vs.length ∧
      ∀ rows, Starts vs rows → (start assume).Fits rows (registers s) := by
  have like := registers_like true s
  obtain ⟨vs, next, _, fits⟩ := Sat.start_rows (width := 32) (assume := limits assume) (r := registers s)
    (holds := fun i => RV32.read (registers s) (.ofNat 5 i)) (by
      intro cond hcond
      obtain ⟨given, hgiven, same⟩ := List.mem_filterMap.1 hcond
      have := hs given hgiven
      cases given <;> cases same <;> simpa [Cond.Holds, Armv6M.Cond.Holds, like.regs] using this)
    (Nat.le_refl _) (by simp) (bytes := []) (by simp) (given := []) (by simp)
  refine ⟨vs, next, fun rows hrows => ?_⟩
  have fits := fits rows hrows
  refine ⟨fits.row, fits.families, fun k hk => ?_, fits.results, fits.sums⟩
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨given, hgiven, same⟩ := List.mem_filterMap.1 hk
    have := hs given hgiven
    cases given <;> cases same <;> refine knownBit_holds ?_ <;> rw [fits.row]
    · rw [like.regs]
      exact this
    · rw [like.flag rfl]
      exact this
  · exact fits.known k hk

/--
The theorem behind every proof about Arm code: if the empty clause follows from the clauses for the claim,
and some input counts, then both pieces of code do the same.
-/
theorem equivalent_of_derived (c : Armv6M.Claim) (input : Armv6M.State) (allowed : c.Allows input)
    (left right : Plan) (room : Nat)
    (last : Derived (clauses (problem c left right) room) (knownFalse (problem c left right)))
    (h : Nat.beq last.clause 0 = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun s hs => ?_⟩
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  unfold problem at hp
  split at hp
  case h_1 => cases hp
  rename_i p q others b hsides
  cases hp
  unfold sides at hsides
  simp only at hsides
  split at hsides
  case h_2 => cases hsides
  rename_i l r hl hr
  split at hsides
  case h_1 => cases hsides
  rename_i a ha
  split at hsides
  case h_1 => cases hsides
  rename_i b' hb
  split at hsides
  case h_2 => cases hsides
  rename_i p' lefts q' rights hleft hright
  cases hsides
  -- the numbers in the rows: first those at the start, and then what each side puts there
  let now : RV32.State := ⟨registers s, fun _ => 0#8⟩
  obtain ⟨first, next, began⟩ := start_rows hs
  have own (i : RV32.Reg) : (start c.assume).row i.toNat = i.toNat := by
    show (Sat.start 32 (limits c.assume)).row i.toNat = _
    exact start_row i.isLt
  have row (i : Nat) (hi : i < 32 + ([] : List (Word × Nat)).length) :
      Puts first ((start c.assume).row i) (held [] now i) := fun rows hrows => by
    have number : (BitVec.ofNat 5 i).toNat = i := by simp at hi ⊢; omega
    have := (began rows hrows).row (.ofNat 5 i)
    rw [number] at this
    rw [this, ← held_reg [] now, number]
  have there : Began layout [] [] now first :=
    ⟨fun i rows hrows => own i ▸ (began rows hrows).row i, rfl, fun slot h => by simp [layout] at h⟩
  obtain ⟨va, lea, fa⟩ := side_fits ha there next began row (by simp)
  obtain ⟨vb, leb, fb⟩ := side_fits hb (there.mono lea) fa.sound.next (fun rows hrows =>
    ⟨(began rows (hrows.of_prefix lea)).row, fa.sound.families rows hrows, fa.sound.known rows hrows,
      fa.sound.results rows hrows, fa.sound.sums rows hrows⟩)
    (fun i hi => (row i hi).mono lea) fa.sound.facts
  obtain ⟨nowa, rowa, enda⟩ := Paths.ended_fits hleft fa
  obtain ⟨nowb, rowb, endb⟩ := Paths.ended_fits hright fb
  -- so both sides end with an odd `x1`, return, and nothing that counts can differ
  obtain ⟨returned, same⟩ := compare_same contradiction fb.sound.next fb.sound.families fb.sound.known
    (fun i hi => (rowa i hi).mono leb) (fun i hi => rowb i hi)
  have odd {row : Nat} {v : Word} (puts : Puts vb row v) (no : ¬ Settles vb ⟨row, 0, false⟩ true) :
      v.getLsbD 0 = true := by
    cases hodd : v.getLsbD 0 with
    | true => rfl
    | false =>
      refine absurd ⟨by simp, fun rows hrows => ?_⟩ no
      simp only [Lit.eval]
      rw [puts rows hrows, hodd]
      rfl
  have odda := odd ((rowa 1 (by simp)).mono leb) (returned _ (.head _))
  have oddb := odd (rowb 1 (by simp)) (returned _ (.tail _ (.head _)))
  replace enda := enda.resolve_right fun ⟨q, hq, guard⟩ => returned _
    (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_append_left _ hq)))) (guard.mono leb)
  replace endb := endb.resolve_right fun ⟨q, hq, guard⟩ => returned _
    (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_append_right _ hq)))) guard
  have equal (i : RV32.Reg) (hi : counts c i.toNat = true) : RV32.read nowa.regs i = RV32.read nowb.regs i := by
    rw [← held_reg [], ← held_reg []]
    exact same i.toNat i.isLt hi
  have enda' := enda.run
  have endb' := endb.run
  rw [ite_eq_left rfl] at enda' endb'
  obtain ⟨sa, runa, enda, -⟩ := ArmImage.returns_of_image hl (registers_like true s) enda' odda
  obtain ⟨sb, runb, endb, -⟩ := ArmImage.returns_of_image hr (registers_like true s) endb' oddb
  refine ⟨_, _, runa, runb, ⟨?_, fun i hi => ?_, fun flags => ?_⟩⟩
  · show RV32.read nowa.regs 1#5 &&& _ = RV32.read nowb.regs 1#5 &&& _
    rw [equal 1#5 rfl]
  · rw [← enda.regs, ← endb.regs]
    refine equal _ ?_
    have := i.isLt
    have number : (place i).toNat = i.val + 2 := by simp [place]; omega
    simp only [counts, number, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq]
    refine .inl (.inr ⟨by omega, fun reg hreg he => hi ?_⟩)
    have : reg = i := Fin.ext (by omega)
    exact this ▸ hreg
  · have equal (f : Armv6M.Flag) : f.read sa.flags = f.read sb.flags := by
      have := equal (flagPlace f) (by cases f <;> simp [counts, flags, flagPlace])
      rw [enda.flag flags, endb.flag flags] at this
      revert this
      generalize f.read sa.flags = x
      generalize f.read sb.flags = y
      cases f <;> revert x y <;> decide
    have n := equal .n
    have z := equal .z
    have c := equal .c
    have v := equal .v
    show sa.flags = sb.flags
    cases hsa : sa.flags
    cases hsb : sb.flags
    simp_all [Armv6M.Flag.read]

end Matchmark.Prove.Sat.Arm
