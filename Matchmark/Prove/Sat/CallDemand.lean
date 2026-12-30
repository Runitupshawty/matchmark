/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.CallRun

/-!
# The conditions of a called function

A description can say what holds for the registers at each call. A proof has to show that on both sides. Each
condition becomes a calculation with one register whose result is a certain number if the condition holds, and that
is one more pair of rows that have to hold the same. That two parts of memory are apart is no calculation: the keys of
the two parts show it (`Matchmark/Prove/Sat/Keys.lean`), or there is no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32 Calls

/-- A calculation with the number in a register: `op` of the number plus `plus`, and `with_`. It gives `result`. -/
structure Test where
  reg : Reg
  plus : Word
  op : Op
  with_ : Word
  result : Word

def Test.Passes (t : Test) (r : Regs) : Prop := t.op.eval (read r t.reg + t.plus) t.with_ = t.result

/-- Whether the condition says that two parts of memory are apart. -/
def aboutParts : Cond → Bool
  | .apart .. => true
  | _ => false

/-- Whether a function that calls others has these bytes, in its frame or in memory that it gets. -/
def isHere (f : Function) (k n : Nat) : Bool := inFrame f.stack k n || f.memory.any fun p => inPart p k n

/-- Whether the keys show that these parts are apart. For the other conditions there is nothing to show this way. -/
def Half.keepsApart (h : Half) (f : Function) (s : Paths) : Cond → Bool
  | .apart a b =>
    ((h.key f s a.reg a.offset).bind fun k => (h.key f s b.reg b.offset).map fun k' =>
      isHere f k a.size && isHere f k' b.size && separate f k a.size k' b.size) == some true
  | _ => true

/-- A test that only numbers pass that meet the condition. There is none for parts of memory that are apart. -/
def testOf : Cond → Option Test
  | .eq reg value => some ⟨reg, 0#32, .xor, value, 0#32⟩
  | .below reg value => some ⟨reg, 0#32, .sltu, value, 1#32⟩
  | .multipleOf reg n =>
    if n = 2 ^ n.log2 ∧ n.log2 < 32 then some ⟨reg, 0#32, .and, .ofNat 32 (n - 1), 0#32⟩ else none
  | .signed reg bits =>
    if 0 < bits ∧ bits < 32 then some ⟨reg, .ofNat 32 (2 ^ (bits - 1)), .sltu, .ofNat 32 (2 ^ bits), 1#32⟩ else none
  | .apart .. => none

/-- The rows with the result of a test and with the number that it has to be. Only the test uses `t0` this way. -/
def Half.test (h : Half) (s : Paths) (t : Test) : Option ((Nat × Nat) × Paths) :=
  (h.calculate s (.imm .add 5#5 t.reg t.plus)).bind fun (h, s) =>
    (h.calculate s (.imm t.op 5#5 5#5 t.with_)).map fun (h, s) =>
      match s.number t.result with
      | (z, s) => ((h.row 5, z), s)

/-- The pairs of rows that hold the same only if all of these conditions hold, except for those about parts -/
def Half.goals (h : Half) (s : Paths) : List Cond → Option (List (Nat × Nat) × Paths)
  | [] => some ([], s)
  | cond :: rest =>
    bif aboutParts cond then h.goals s rest
    else (testOf cond).bind fun t => (h.test s t).bind fun (goal, s) => s.ready fun s =>
      (h.goals s rest).map fun (goals, s) => (goal :: goals, s)

/-- The same if all conditions about parts hold -/
def Half.demand (h : Half) (f : Function) (s : Paths) (assume : List Cond) : Option (List (Nat × Nat) × Paths) :=
  bif assume.all (h.keepsApart f s) then h.goals s assume else none

/-- The two rows of each pair hold the same. -/
def Met (goals : List (Nat × Nat)) (vs : List Word) : Prop :=
  ∀ g ∈ goals, ∀ v v', Puts vs g.1 v → Puts vs g.2 v' → v = v'

variable {f : Function} {S : Stack} {s₀ now : RV32.State} {h : Half} {s s' : Paths} {vs : List Word} {r : Regs}
  {val : Nat → BitVec 8}

theorem isHere_iff {k n : Nat} : isHere f k n = true ↔ Here f k n := by simp [isHere, Here]

theorem Half.keepsApart_holds {a b : Part} (ready : f.Ready S s₀.regs) (sound : s.Sound vs anywhere)
    (own : h.At f S s₀ vs now) (run : h.keepsApart f s (.apart a b) = true) : (Cond.apart a b).Holds now.regs := by
  obtain ⟨k, hk, run⟩ := Option.bind_eq_some_iff.1 (eq_of_beq run)
  obtain ⟨k', hk', run⟩ := Option.map_eq_some_iff.1 run
  simp only [Bool.and_eq_true] at run
  intro address ⟨left, right⟩
  obtain ⟨j, hj, same⟩ := has_byte left
  obtain ⟨j', hj', same'⟩ := has_byte right
  refine separate_holds ready (isHere_iff.1 run.1.1) (isHere_iff.1 run.1.2) run.2 hj hj' ?_
  rw [Half.key_holds sound own hk, Half.key_holds sound own hk']
  exact same.symm.trans same'

theorem testOf_holds {cond : Cond} {t : Test} (ht : testOf cond = some t) (passes : t.Passes r) : cond.Holds r := by
  cases cond with
  | eq reg value =>
    cases ht
    simpa [Test.Passes, Op.eval, Cond.Holds] using passes
  | below reg value =>
    cases ht
    simpa [Test.Passes, Op.eval, Cond.Holds, BitVec.ult] using passes
  | multipleOf reg n =>
    simp only [testOf] at ht
    split at ht
    · rename_i ok
      cases ht
      have small : 2 ^ n.log2 < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) ok.2
      have := congrArg BitVec.toNat passes
      simp only [Op.eval, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (show n - 1 < 2 ^ 32 by omega)] at this
      rw [Cond.Holds]
      rw [ok.1, Nat.and_two_pow_sub_one_eq_mod] at this
      rw [ok.1]
      simpa using this
    · cases ht
  | signed reg bits =>
    simp only [testOf] at ht
    split at ht
    · rename_i ok
      cases ht
      obtain ⟨k, rfl⟩ : ∃ k, bits = k + 1 := ⟨bits - 1, by omega⟩
      have small : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      have less : ((read r reg + .ofNat 32 (2 ^ k)).ult (.ofNat 32 (2 ^ (k + 1)))) = true := by
        simpa [Test.Passes, Op.eval] using passes
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.pow_succ 2 k] at less
      have cast : (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := by simp
      rw [Cond.Holds, Nat.add_sub_cancel, cast, BitVec.toInt_eq_toNat_cond]
      generalize 2 ^ k = p at *
      have := (read r reg).isLt
      split <;> omega
    · cases ht
  | apart a b => cases ht

theorem Half.test_holds {t : Test} {goal : Nat × Nat} (holds : h.Holds vs r val) (sound : s.Sound vs anywhere)
    (run : h.test s t = some (goal, s')) : ∃ vs', vs <+: vs' ∧ s'.Sound vs' anywhere ∧
      Puts vs' goal.1 (t.op.eval (read r t.reg + t.plus) t.with_) ∧ Puts vs' goal.2 t.result := by
  obtain ⟨⟨h1, s1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨vs1, le1, sound1, _, _, holds1⟩ := Half.calculate_holds holds sound run1
  obtain ⟨⟨h2, s2⟩, run2, same⟩ := Option.map_eq_some_iff.1 run
  obtain ⟨vs2, le2, sound2, _, _, holds2⟩ := Half.calculate_holds holds1 sound1 run2
  obtain ⟨vs3, le3, sound3, _, hz⟩ := Paths.number_holds sound2 t.result
  cases same
  refine ⟨vs3, (le1.trans le2).trans le3, sound3, ?_, hz⟩
  have value := (holds2.reg 5#5).mono le3
  simpa [RV32.exec, RV32.read, RV32.write, Op.eval] using value

theorem Half.goals_hold {assume : List Cond} {goals : List (Nat × Nat)} (holds : h.Holds vs r val)
    (sound : s.Sound vs anywhere) (run : h.goals s assume = some (goals, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' anywhere ∧
      (Met goals vs' → ∀ cond ∈ assume, aboutParts cond = false → cond.Holds r) := by
  induction assume generalizing s vs goals with
  | nil =>
    cases run
    exact ⟨vs, List.prefix_rfl, sound, fun _ _ h => nomatch h⟩
  | cons cond rest ih =>
    unfold Half.goals at run
    cases parts : aboutParts cond <;> rw [parts] at run
    · obtain ⟨t, ht, run⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨⟨goal, s1⟩, run1, run⟩ := Option.bind_eq_some_iff.1 run
      dsimp only at run
      rw [Paths.ready_eq] at run
      obtain ⟨⟨more, s2⟩, run2, same⟩ := Option.map_eq_some_iff.1 run
      cases same
      obtain ⟨vs1, le1, sound1, left, right⟩ := Half.test_holds holds sound run1
      obtain ⟨vs2, le2, sound2, all⟩ := ih (holds.mono le1) sound1 run2
      refine ⟨vs2, le1.trans le2, sound2, fun met => ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact fun _ => testOf_holds ht (met goal (.head _) _ _ (left.mono le2) (right.mono le2))
      · exact all (fun g hg => met g (.tail _ hg)) c hc
    · obtain ⟨vs1, le1, sound1, all⟩ := ih holds sound run
      refine ⟨vs1, le1, sound1, fun met c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact fun no => by rw [parts] at no; cases no
      · exact all met c hc

theorem Half.demand_filled {assume : List Cond} {goals : List (Nat × Nat)} (holds : h.Holds vs r val)
    (sound : s.Sound vs anywhere) (run : h.demand f s assume = some (goals, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' anywhere :=
  let ⟨vs', le, sound', _⟩ := Half.goals_hold holds sound (of_bif run).2
  ⟨vs', le, sound'⟩

theorem Half.demand_holds {assume : List Cond} {goals : List (Nat × Nat)} (ready : f.Ready S s₀.regs)
    (own : h.At f S s₀ vs now) (sound : s.Sound vs anywhere) (run : h.demand f s assume = some (goals, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' anywhere ∧ (Met goals vs' → ∀ cond ∈ assume, cond.Holds now.regs) := by
  obtain ⟨apart, run⟩ := of_bif run
  obtain ⟨vs', le, sound', all⟩ := Half.goals_hold own.holds sound run
  refine ⟨vs', le, sound', fun met cond mem => ?_⟩
  cases parts : aboutParts cond with
  | false => exact all met cond mem parts
  | true =>
    cases cond with
    | apart a b => exact Half.keepsApart_holds ready sound own (List.all_eq_true.1 apart _ mem)
    | eq | below | multipleOf | signed => cases parts

end Matchmark.Prove.Sat
