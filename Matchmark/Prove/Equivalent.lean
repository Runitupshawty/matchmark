/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Prove.Sat.Solve
import Matchmark.Prove.Workshop
import Matchmark.Trusted.ClaimFile

/-!
# Looking for a proof that both pieces of code do the same

There are two ways. The first one turns the claim into clauses about single bits and lets a SAT
solver find out how they contradict each other. Lean's kernel can go through its steps, so this
settles every claim for which there is time enough, but loops are not covered yet.

The other way is only for code without branches. It runs both sides on unknown register values. That
leaves equations between 32-bit numbers, which Lean's tactics try to prove. The SAT solver is asked
about those that stay open: its word alone is not a proof, but it tells whether looking further makes
sense.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Equivalent

open RV32
open System (FilePath)

/-- How the search ended. -/
inductive Outcome
  | proved (exported : FilePath)
  /-- a SAT solver found that nothing differs, but that is not a proof; what is left to prove -/
  | solved (reason : String)
  /-- a SAT solver found an input that may show a difference -/
  | refuted (input : Input)
  | failed (reason : String)

/-- A proof from the SAT solver's steps, which are in the file `steps.txt`. -/
private def draftFromSteps (start : Input) (limit families : Nat) : Draft :=
  let room := Sat.depthFor families
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Sat.Load"]
    lemmas := s!"load_steps last (Matchmark.Prove.Sat.problem claim {limit}) {room} \"steps.txt\"\n"
    proof :=
s!"  exact Matchmark.Prove.Sat.equivalent_of_derived claim ({start.source})
    (by decide +kernel) {limit} {room} last (by decide +kernel)" }

/-- Whether some branch or jump goes back to an earlier instruction, or to itself. -/
private def goesBack (code : List Word) : Bool :=
  code.zipIdx.any fun (word, index) =>
    match decode word with
    | some (.branch _ _ _ offset) | some (.jump offset) =>
      (RV32.target code index offset).any (· ≤ index)
    | _ => false

/-- Looks for a proof with clauses about single bits. -/
private def withBits (w : Workshop) (start : Input) (seconds : Nat) : IO Outcome := do
  if goesBack w.claim.left || goesBack w.claim.right then
    return .failed "Matchmark cannot prove yet that code with loops does the same."
  -- code that only goes forward gets to each instruction once
  let limit := max w.claim.left.length w.claim.right.length
  let some problem := Sat.problem w.claim limit
    | return .failed "a branch may lead out of the code, or to an instruction that the model does not cover"
  let began ← IO.monoMsNow
  match ← Sat.solve w.dir (w.programs / "cadical") problem seconds with
  | .failed reason => return .failed reason
  | .input rows =>
    return .refuted <| rows.zipIdx.filterMap fun (value, i) =>
      if value = 0#32 then none else some (.ofNat 5 i, value)
  | .contradiction steps =>
    IO.FS.writeFile (w.dir / "steps.txt") steps
    let spent := ((← IO.monoMsNow) - began) / 1000
    match ← w.try (draftFromSteps start limit problem.families.length) (max 1 (seconds - spent)) with
    | .ok exported => return .proved exported
    | .error _ => return .solved "Lean's kernel did not get through the SAT solver's steps."

/--
The proof with tactics, for these instructions on the two sides. `finish` is the tactic for the
equations that are left at the end.
-/
private def draft (left right : List Instr) (start : Input) (finish : String) : Draft :=
  -- the registers after the code, when they held `r` before
  let final (code : List Instr) := code.foldl (fun s i => s!"(exec {s} ({reprStr i}))") "r"
  let exit (code : List Instr) := s!"⟨read {final code} 1#5 &&& 0xfffffffe#32, {final code}, mem⟩"
  let returns (code : List Instr) :=
    s!"returns_of_instructions (is := [{", ".intercalate (code.map reprStr)}]) (by decide +kernel) r mem"
  let written := (left ++ right).filterMap fun
    | .reg _ rd .. | .imm _ rd .. | .lui rd _ => if rd = 0#5 then none else some rd
    | .branch .. | .jump .. | .load .. | .store .. | .ret => none
  let cases := String.join <| written.eraseDups.map fun reg =>
    s!"    all_goals try (by_cases h{reg.toNat} : i = {Challenge.reg reg} <;>\n" ++
    "      (try simp_all only [exec, Symbolic.read_write_other]) <;>\n" ++
    "      simp_all [claim, RV32.read, write, exec, Op.eval])\n"
  { verdict := .equivalent
    imports := ["Matchmark.Prove.Symbolic"]
    lemmas := "open Matchmark.Prove\n\nset_option linter.all false\n"
    proof :=
s!"  refine ⟨⟨{start.source}, by simp [Claim.Allows, claim, Cond.Holds, RV32.read]⟩, ?_⟩
  intro ⟨r, mem⟩ conditions
  simp [Claim.Allows, claim, Symbolic.holds_below, Symbolic.holds_eq, RV32.read] at conditions
  refine ⟨{exit left}, {exit right},
    {returns left},
    {returns right}, ?_, ?_⟩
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

/-- Looks for a proof with tactics, for these instructions on the two sides. -/
private def withTactics (w : Workshop) (left right : List Instr) (start : Input) (seconds : Nat) :
    IO Outcome := do
  let began ← IO.monoMsNow
  match ← w.try (draft left right start "settle") (max 1 (seconds / 2)) with
  | .ok exported => return .proved exported
  | .error messages =>
    let goal := leftToProve messages
    -- the two sides are never the same, so any input will do
    if goal = some "False" then return .refuted start
    let reason := match goal with
      | some goal => s!"Left to prove: {goal}"
      | none => s!"The search stopped: {firstError messages}"
    let spent := ((← IO.monoMsNow) - began) / 1000
    match ← w.try (draft left right start "first | rfl | bv_decide") (max 1 (seconds - spent)) with
    | .ok _ => return .solved reason
    | .error answer =>
      let input := counterexample answer
      if input.isEmpty then return .failed reason
      else return .refuted (input ++ start.filter fun (reg, _) => (input.lookup reg).isNone)

/-- Looks for a proof for about this long at most. -/
def prove (w : Workshop) (seconds : Nat) : IO Outcome := do
  let some start := Input.meeting w.claim.assume | return .failed "No input meets the conditions."
  -- some would be proved, for example with the same numbers in every run, but none of it on purpose
  if (w.claim.left ++ w.claim.right).any needsM then
    return .failed "Matchmark cannot prove yet that code with multiplications or divisions does the same."
  let began ← IO.monoMsNow
  let first ← withBits w start (max 1 (2 * seconds / 3))
  if first matches .proved _ | .refuted _ then return first
  let (some left, some right) := (instructions w.claim.left, instructions w.claim.right)
    | return first
  let spent := ((← IO.monoMsNow) - began) / 1000
  let second ← withTactics w left right start (max 1 (seconds - spent))
  match first, second with
  | .solved _, .failed _ => return first
  | _, _ => return second

end Matchmark.Prove.Equivalent
