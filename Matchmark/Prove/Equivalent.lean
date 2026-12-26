/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Workshop

/-! # Looking for a proof that both pieces of code do the same -/

set_option autoImplicit false

namespace Matchmark.Prove.Equivalent

open System (FilePath)
open RV32

/-- Source copied into each throwaway project. -/
def library : List (String × String) :=
  [("Matchmark/Prove/Symbolic.lean", include_str "Symbolic.lean")]

private def instructions (code : List Word) : List Instr :=
  code.filterMap decode |>.filter (· != .ret)

private def destination : Instr → Option Reg
  | .reg _ rd .. | .imm _ rd .. | .lui rd .. => some rd
  | .ret => none

private def state (code : List Instr) : String :=
  code.foldl (fun s i => s!"(exec {s} ({reprStr i}))") "r"

private def steps (code : List Instr) : String :=
  String.join (code.map fun i =>
    s!"    rw [Matchmark.Prove.Symbolic.run_step (i := ({reprStr i})) (by decide +kernel) (by decide)]\n") ++
  "    rw [Matchmark.Prove.Symbolic.run_ret (by decide +kernel)]\n"

/-- The second form asks a solver for a diagnosis; its exported proof is never returned. -/
private def draft (c : Claim) (input : Input) (sat : Bool := false) : Draft := Id.run do
  let left := instructions c.left
  let right := instructions c.right
  let regs := ((left ++ right).filterMap destination).eraseDups.filter (· != 0#5)
  let inputCode := input.foldr (fun (i, v) rest =>
    s!"(fun j => if j = {Challenge.reg i} then {Challenge.word v} else {rest} j)") "(fun _ => 0#32)"
  let regCases := String.join (regs.map fun i =>
    s!"      all_goals try (by_cases h{ i.toNat } : i = {Challenge.reg i} <;> (try simp_all only [exec, Matchmark.Prove.Symbolic.read_write_other]) <;> simp_all [claim, RV32.read, write, exec, Op.eval])\n")
  let proof :=
    s!"  refine ⟨⟨{inputCode}, by simp [Claim.Allows, claim, Cond.Holds, RV32.read]⟩, ?_⟩\n" ++
    "  intro r hr\n" ++
    "  have conditions := hr\n" ++
    "  simp [Claim.Allows, claim, Cond.Holds] at conditions\n" ++
    s!"  refine ⟨⟨read {state left} 1#5 &&& 0xfffffffe#32, {state left}⟩, " ++
    s!"⟨read {state right} 1#5 &&& 0xfffffffe#32, {state right}⟩, ?_, ?_, ?_⟩\n" ++
    s!"  · change run {Challenge.list Challenge.word c.left} r = _\n" ++ steps left ++
    s!"  · change run {Challenge.list Challenge.word c.right} r = _\n" ++ steps right ++
    "  · change _ ∧ ∀ i : Reg, i ∉ claim.mayDiffer → _\n    constructor\n" ++
    "    · simp [RV32.read, write, exec, Op.eval, conditions]\n" ++
    "      all_goals first | (solve | rfl | ac_rfl | exact Matchmark.Prove.Symbolic.neg_eq_xor _ | bv_normalize | bv_omega | grind) | skip\n" ++
    "    · intro i hi\n" ++ regCases ++
    "      all_goals try simp_all [RV32.read, write, exec, Op.eval]\n" ++
    "      all_goals first | (solve | rfl | ac_rfl | exact Matchmark.Prove.Symbolic.neg_eq_xor _ | bv_normalize | bv_omega | grind) | skip\n"
  let proof := if sat then proof.replace
    "first | (solve | rfl | ac_rfl | exact Matchmark.Prove.Symbolic.neg_eq_xor _ | bv_normalize | bv_omega | grind) | skip"
    "first | rfl | ac_rfl | bv_decide" else proof
  return { verdict := .equivalent, imports := ["Matchmark.Prove.Symbolic"], proof }

/-- Try a kernel-checkable proof, then use any remaining time for a solver diagnosis. -/
def prove (w : Workshop) (seconds : Nat) : IO (Except String FilePath) := do
  let some input := Input.meeting w.claim.assume
    | return .error "no input meets the conditions"
  let started ← IO.monoMsNow
  let firstBudget := if seconds ≥ 8 then seconds / 2 else seconds
  match ← w.try (draft w.claim input) firstBudget with
  | .ok p => return .ok p
  | .error firstError =>
    let elapsed := ((← IO.monoMsNow) - started + 999) / 1000
    let left := seconds - elapsed
    let diagnostics := (firstError.splitOn "error:").drop 1
    let equation := match diagnostics with
      | e :: _ => ((e.splitOn "warning:").head!).take 1800 |>.toString
      | [] => firstError.take 500 |>.toString
    let written := ((instructions w.claim.left ++ instructions w.claim.right).filterMap destination).eraseDups
    let register := match written.find? (fun i => equation.contains s!"i = {Challenge.reg i}") with
      | some i => s!"x{i.toNat}"
      | none => "the return address or a register"
    if left < 2 then
      return .error s!"No kernel-checkable proof was found before the time limit. Details: {equation}"
    match ← w.try (draft w.claim input true) left with
    | .ok _ =>
      return .error s!"A SAT solver found no difference, but no proof that Lean's kernel can check was found. Equation for {register}: {equation}"
    | .error satError =>
      let details := match (satError.splitOn "error:").drop 1 with
        | e :: _ => ((e.splitOn "warning:").head!).take 1800 |>.toString
        | [] => satError.take 500 |>.toString
      return .error s!"No kernel-checkable proof was found. Equation for {register}: {equation} SAT solver result: {details}"

end Matchmark.Prove.Equivalent
