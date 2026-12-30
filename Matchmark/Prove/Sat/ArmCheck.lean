/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Arm
import Matchmark.Prove.Sat.Check

/-!
# From a computed answer to a proof about an Arm claim

What `Check` does for RISC-V, for the calculations that `Arm` makes of Arm code. Both use the same rows,
the same clauses for each calculation, and the same comparison at the end. Only the start differs, because
a condition can also be about one bit or a flag, and Arm code with branches is not covered.

`bx lr` returns only if the lowest bit of `lr` is one when it runs. So the clause for the comparison also
says that it could be zero at the end of either side, and a proof is found only if that is ruled out. `lr`
always counts: with its lowest bit one on both sides, the two return addresses are the same exactly when the
two values of `lr` are.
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

/-- The link register. -/
abbrev lr : Armv6M.Reg := ⟨14, by decide⟩

/-- Does calculations one after the other. -/
def calculate : List RV32.Instr → State → Option State
  | [], s => some s
  | i :: rest, s =>
    match step s i with
    | none => none
    | some s => ready s.next fun next => calculate rest { s with next }

/-- The registers that count: `lr`, which gives the return address, those that may not differ and, if the claim
compares them, the flags. -/
def counts (c : Armv6M.Claim) (i : Nat) : Bool :=
  (2 ≤ i && i ≤ 16 && (i == 16 || !c.mayDiffer.any fun reg => reg.val + 2 == i)) ||
    (c.compareFlags && 17 ≤ i && i ≤ 20)

/-- Whether the calculations follow the flags: the claim compares them, or an instruction takes C in. -/
def follows (c : Armv6M.Claim) : Bool :=
  c.compareFlags || (c.left ++ c.right).any fun w => (Armv6M.decode w).any readsCarry

/-- The clauses for an Arm claim. They contradict each other if it holds. -/
def problem (c : Armv6M.Claim) : Option Problem :=
  match calculations (follows c) c.left c.align 0 c.left, calculations (follows c) c.right c.align 0 c.right with
  | some left, some right =>
    let s := start c.assume
    match calculate left s with
    | none => none
    | some a =>
      -- the right side starts with the same registers, and may use what the left side calculated
      match calculate right { a with row := s.row } with
      | none => none
      | some b =>
        some (compare 32 (counts c) [⟨a.row (place lr).toNat, 0, false⟩, ⟨b.row (place lr).toNat, 0, false⟩]
          a.row b.row b.next b.families b.known)
  | _, _ => none

/-- The rows that hold `lr` at the end of the left side and of the right side, as in `problem`. -/
def endRows (c : Armv6M.Claim) : Option (Nat × Nat) := do
  let left ← calculations (follows c) c.left c.align 0 c.left
  let right ← calculations (follows c) c.right c.align 0 c.right
  let s := start c.assume
  let a ← calculate left s
  let b ← calculate right { a with row := s.row }
  return (a.row (place lr).toNat, b.row (place lr).toNat)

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

theorem calculate_fits {is : List RV32.Instr} {s s' : State} {vs : List Word} {r : RV32.Regs}
    (h : calculate is s = some s') (next : s.next = vs.length)
    (fits : ∀ rows, Starts vs rows → s.Fits rows r) :
    ∃ vs', vs <+: vs' ∧ s'.next = vs'.length ∧
      ∀ rows, Starts vs' rows → s'.Fits rows (is.foldl RV32.exec r) := by
  induction is generalizing s vs r with
  | nil =>
    cases h
    exact ⟨vs, List.prefix_rfl, next, fits⟩
  | cons i rest ih =>
    simp only [calculate, ready_eq] at h
    split at h
    · cases h
    · rename_i t ht
      have le : vs <+: vs ++ newRows r i := List.prefix_append ..
      have done (rows : Nat → Word) (hrows : Starts (vs ++ newRows r i) rows) :=
        step_fits ht (fits rows (hrows.of_prefix le)) fun j hj => next ▸ hrows.behind hj
      obtain ⟨vs', le', next', fits'⟩ := ih h
        (by rw [(done _ (starts_getD _)).2, next, List.length_append]) fun rows hrows => (done rows hrows).1
      exact ⟨vs', le.trans le', next', fits'⟩

/-- What a contradiction means if the places are the 32 registers. -/
theorem registers_same {counts : Nat → Bool} {others : List Lit} {a b : Nat → Nat} {next : Nat}
    {families : List Family} {known : List Known} {vs : List Word} {ra rb : RV32.Regs}
    (contradiction : ∀ rows,
      (∀ f ∈ (compare 32 counts others a b next families known).families, f.Holds rows) →
      (∀ k ∈ (compare 32 counts others a b next families known).known, k.Holds rows) → False)
    (hnext : next = vs.length) (hfamilies : ∀ rows, Starts vs rows → ∀ f ∈ families, f.Holds rows)
    (hknown : ∀ rows, Starts vs rows → ∀ k ∈ known, k.Holds rows)
    (rowa : ∀ i : RV32.Reg, Puts vs (a i.toNat) (RV32.read ra i))
    (rowb : ∀ i : RV32.Reg, Puts vs (b i.toNat) (RV32.read rb i)) :
    (∀ l ∈ others, ¬ Settles vs l true) ∧
      ∀ i : RV32.Reg, counts i.toNat = true → RV32.read ra i = RV32.read rb i := by
  have number (i : Nat) (hi : i < 32) : (BitVec.ofNat 5 i).toNat = i := by simp; omega
  obtain ⟨returned, same⟩ := compare_same (va := fun i => RV32.read ra (.ofNat 5 i))
    (vb := fun i => RV32.read rb (.ofNat 5 i)) contradiction hnext hfamilies hknown
    (fun i hi => by simpa only [number i hi] using rowa (.ofNat 5 i))
    (fun i hi => by simpa only [number i hi] using rowb (.ofNat 5 i))
  exact ⟨returned, fun i hi => by simpa using same i.toNat i.isLt hi⟩

/--
The theorem behind every proof about Arm code: if the empty clause follows from the clauses for the claim,
and some input counts, then both pieces of code do the same.
-/
theorem equivalent_of_derived (c : Armv6M.Claim) (input : Armv6M.State) (allowed : c.Allows input)
    (room : Nat) (last : Derived (clauses (problem c) room) (knownFalse (problem c)))
    (h : Nat.beq last.clause 0 = true) : c.Equivalent := by
  refine ⟨⟨input, allowed⟩, fun s hs => ?_⟩
  obtain ⟨_, hp, contradiction⟩ := contradiction_of_derived last h
  unfold problem at hp
  simp only at hp
  split at hp
  case h_2 => cases hp
  rename_i left right hleft hright
  split at hp
  case h_1 => cases hp
  rename_i a ha
  split at hp
  case h_1 => cases hp
  rename_i b hb
  cases hp
  -- the numbers in the rows: first those at the start, and then what each side puts there
  obtain ⟨first, next, began⟩ := start_rows hs
  obtain ⟨va, lea, nexta, fa⟩ := calculate_fits ha next began
  obtain ⟨vb, leb, nextb, fb⟩ := calculate_fits hb nexta fun rows hrows =>
    ⟨(began rows (hrows.of_prefix lea)).row, (fa rows hrows).families, (fa rows hrows).known,
      (fa rows hrows).results, (fa rows hrows).sums⟩
  obtain ⟨returned, same⟩ := registers_same contradiction nextb (fun rows hrows => (fb rows hrows).families)
    (fun rows hrows => (fb rows hrows).known)
    (fun i rows hrows => (fa rows (hrows.of_prefix leb)).row i) fun i rows hrows => (fb rows hrows).row i
  -- so both sides end with an odd `lr`, return, and nothing that counts can differ
  have like := registers_like (follows c) s
  have oddAt {row : Nat} {v : Word} (puts : Puts vb row v) (l : Lit) (hl : l = ⟨row, 0, false⟩)
      (no : ¬ Settles vb l true) : v.getLsbD 0 = true := by
    subst hl
    cases hodd : v.getLsbD 0 with
    | true => rfl
    | false =>
      refine absurd ⟨by simp, fun rows hrows => ?_⟩ no
      simp only [Lit.eval]
      rw [puts rows hrows, hodd]
      rfl
  have odda := oddAt (fun rows hrows => (fa rows (hrows.of_prefix leb)).row (place lr)) _ rfl
    (returned _ (.head _))
  have oddb := oddAt (fun rows hrows => (fb rows hrows).row (place lr)) _ rfl
    (returned _ (.tail _ (.head _)))
  obtain ⟨sa, runa, enda⟩ := calculations_run (index := 0) hleft rfl like odda
  obtain ⟨sb, runb, endb⟩ := calculations_run (index := 0) hright rfl like oddb
  have sameLr : sa.regs lr = sb.regs lr := by
    rw [← enda.regs, ← endb.regs]
    exact same _ (by simp [counts, place])
  refine ⟨_, _, runa, runb, ⟨by simp only [sameLr], fun i hi => ?_, fun flags => ?_⟩⟩
  · rw [← enda.regs, ← endb.regs]
    refine same _ ?_
    have := i.isLt
    have number : (place i).toNat = i.val + 2 := by simp [place]; omega
    simp only [counts, number, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq]
    refine .inl ⟨by omega, .inr fun reg hreg he => hi ?_⟩
    have : reg = i := Fin.ext (by omega)
    exact this ▸ hreg
  · have followed : follows c = true := by simp [follows, flags]
    have equal (f : Armv6M.Flag) : f.read sa.flags = f.read sb.flags := by
      have := same (flagPlace f) (by cases f <;> simp [counts, flags, flagPlace])
      rw [enda.flag followed, endb.flag followed] at this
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
