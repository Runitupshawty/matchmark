/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Workshop
import Matchmark.Trusted.ClaimFile

/-!
# Looking for a proof that both pieces of code do the same

The proof runs both sides on unknown register values. That leaves equations between 32-bit
numbers, which Lean's tactics try to prove. A SAT solver is asked about those that stay open: its
word is not a proof, but it tells whether looking further makes sense.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Equivalent

open RV32
open System (FilePath)

/-- The lemmas that the proofs use, copied into the workshop. -/
def library : List (String × String) :=
  [("Matchmark/Prove/Symbolic.lean", include_str "Symbolic.lean")]

/-- How the search ended. -/
inductive Outcome
  | proved (exported : FilePath)
  /-- a SAT solver found that nothing differs, but that is not a proof; what is left to prove -/
  | solved (reason : String)
  /-- a SAT solver found an input that may show a difference -/
  | refuted (input : Input)
  | failed (reason : String)

/-- The proof. `finish` is the tactic for the equations that are left at the end. -/
private def draft (c : Claim) (start : Input) (finish : String) : Draft :=
  let instructions (code : List Word) := (code.filterMap decode).filter (· ≠ .ret)
  let left := instructions c.left
  let right := instructions c.right
  -- the registers after the code, when they held `r` before
  let final (code : List Instr) := code.foldl (fun s i => s!"(exec {s} ({reprStr i}))") "r"
  let exit (code : List Instr) := s!"⟨read {final code} 1#5 &&& 0xfffffffe#32, {final code}⟩"
  let steps (code : List Instr) := String.join <| code.map fun i =>
    s!"    rw [Symbolic.run_step (i := ({reprStr i})) (by decide +kernel) (by decide)]\n"
  let written := (left ++ right).filterMap fun
    | .reg _ rd .. | .imm _ rd .. | .lui rd _ => if rd = 0#5 then none else some rd
    | .ret => none
  let cases := String.join <| written.eraseDups.map fun reg =>
    s!"    all_goals try (by_cases h{reg.toNat} : i = {Challenge.reg reg} <;>\n" ++
    "      (try simp_all only [exec, Symbolic.read_write_other]) <;>\n" ++
    "      simp_all [claim, RV32.read, write, exec, Op.eval])\n"
  let input := start.foldr (fun (reg, value) rest =>
    s!"if i = {Challenge.reg reg} then {Challenge.word value} else {rest}") "0#32"
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Symbolic"]
    lemmas := "open Matchmark.Prove\n\nset_option linter.all false\n"
    proof :=
s!"  refine ⟨⟨fun i => {input}, by simp [Claim.Allows, claim, Cond.Holds, RV32.read]⟩, ?_⟩
  intro r conditions
  simp [Claim.Allows, claim, Symbolic.holds_below, Symbolic.holds_eq, RV32.read] at conditions
  refine ⟨{exit left}, {exit right}, ?_, ?_, ?_, ?_⟩
  · change run {Challenge.list Challenge.word c.left} r = _
{steps left}    rw [Symbolic.run_ret (by decide +kernel)]
  · change run {Challenge.list Challenge.word c.right} r = _
{steps right}    rw [Symbolic.run_ret (by decide +kernel)]
  · simp [RV32.read, write, exec, Op.eval, conditions]
    all_goals {finish}
  · intro i compared
{cases}    all_goals try simp_all [RV32.read, write, exec, Op.eval]
    all_goals {finish}" }

/-- The first equation that Lean could not prove, in one line and with the usual register names. -/
private def leftToProve (messages : String) : Option String := do
  let _ :: goal :: _ := messages.splitOn "⊢ " | none
  let lines := goal.splitOn "\n"
  let text := " ".intercalate <|
    (lines.take 1 ++ (lines.drop 1).takeWhile (·.startsWith " ")).map (·.trimAscii.toString)
  return (List.range 32).foldl (init := text.replace "#32" "") fun text i =>
    text.replace s!"r {i}#5" (ClaimFile.regName (.ofNat 5 i))

private def firstError (messages : String) : String :=
  (((messages.splitOn "error: ").getD 1 messages).splitOn "\n").headD ""

/-- The input in a SAT solver's counterexample, which has lines such as `r 10#5 = 7#32`. -/
private def counterexample (messages : String) : Input :=
  (messages.splitOn "\n").filterMap fun line => do
    let [name, value] := line.splitOn " = " | none
    let reg ← (List.range 32).find? fun i => name == s!"r {i}#5"
    let value ← (ClaimFile.number (value.replace "#32" "")).toOption
    return (.ofNat 5 reg, value)

/-- Looks for a proof for about this long at most. -/
def prove (w : Workshop) (seconds : Nat) : IO Outcome := do
  let some start := Input.meeting w.claim.assume | return .failed "No input meets the conditions."
  let began ← IO.monoMsNow
  match ← w.try (draft w.claim start "settle") (max 1 (seconds / 2)) with
  | .ok exported => return .proved exported
  | .error messages =>
    let goal := leftToProve messages
    -- the two sides are never the same, so any input will do
    if goal = some "False" then return .refuted start
    let reason := match goal with
      | some goal => s!"Left to prove: {goal}"
      | none => s!"The search stopped: {firstError messages}"
    let spent := ((← IO.monoMsNow) - began) / 1000
    match ← w.try (draft w.claim start "first | rfl | bv_decide") (max 1 (seconds - spent)) with
    | .ok _ => return .solved reason
    | .error answer =>
      let input := counterexample answer
      if input.isEmpty then return .failed reason
      else return .refuted (input ++ start.filter fun (reg, _) => (input.lookup reg).isNone)

end Matchmark.Prove.Equivalent
