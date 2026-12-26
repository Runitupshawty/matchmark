/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.RV32
import Tests.Suite

/-!
Compares the processor model with independent tools: GNU objdump for reading
instruction words, and QEMU and Sail for running them. What the tools said is recorded in `Tests/data/` by
`tools/model_check.py`, so this needs neither of them. `docs/model-check.md` explains the files.
-/

set_option autoImplicit false

namespace Tests.ModelCheck

open Matchmark.RV32

/-- The operations by their number in the files. -/
def ops : Array Op := #[.add, .sub, .sll, .slt, .sltu, .xor, .srl, .sra, .or, .and]

/-- A line of `decode.txt`: the word, and what objdump made of it. -/
def recorded : List Nat → Option (Word × Option Instr)
  | [w, kind, op, rd, rs1, last] => do
    let reg (n : Nat) : Reg := .ofNat 5 n
    let op ← ops[op]?
    let instr ← match kind with
      | 0 => some none
      | 1 => some (some (.reg op (reg rd) (reg rs1) (reg last)))
      | 2 => some (some (.imm op (reg rd) (reg rs1) (.ofNat 32 last)))
      | 3 => some (some (.lui (reg rd) (.ofNat 32 last)))
      | 4 => some (some .ret)
      | _ => none
    return (.ofNat 32 w, instr)
  | _ => none

def checkDecode (line : List Nat) : Option String := do
  let some (w, expected) := recorded line | some s!"unreadable line {line}"
  if decode w = expected then none
  else some s!"{w.toHex}: objdump says {repr expected}, the model says {repr (decode w)}"

/-- The registers before the instruction: `x` in rs1, then `y` in rs2, zero in all others. -/
def before (i : Instr) (x y : Word) : Regs :=
  match i with
  | .reg _ _ rs1 rs2 => write (write (fun _ => 0) rs1 x) rs2 y
  | .imm _ _ rs1 _ => write (fun _ => 0) rs1 x
  | .lui .. => fun _ => 0
  | .ret => write (fun _ => 0) 1 x

def destination : Instr → Reg
  | .reg _ rd _ _ | .imm _ rd _ _ | .lui rd _ => rd
  | .ret => 0

/-- A recorded execution: the word, both inputs, and the destination result. -/
def checkExecute : List Nat → Option String
  | [w, x, y, result] => do
    let some i := decode (.ofNat 32 w) | some s!"{w}: the model does not cover it"
    let start := before i (.ofNat 32 x) (.ofNat 32 y)
    let after := exec start i
    let expected := write start (destination i) (.ofNat 32 result)
    let wrong ← (List.range 32).find? fun n => read after (.ofNat 5 n) != read expected (.ofNat 5 n)
    some <| s!"{repr i} with {x} and {y}: x{wrong} is {read after (.ofNat 5 wrong)} in the model " ++
      s!"and {read expected (.ofNat 5 wrong)} in the recording"
  | line => some s!"unreadable line {line}"

/-- Checks every line of a file that has to have exactly `count` lines. -/
def file (path : System.FilePath) (count : Nat) (problem : List Nat → Option String) :
    IO Result := do
  let lines ← IO.FS.lines path
  let problems := lines.filterMap fun line =>
    match (line.splitOn " ").mapM String.toNat? with
    | some numbers => problem numbers
    | none => some s!"unreadable line {line}"
  let missing := if lines.size = count then [] else [s!"{path} has {lines.size} lines, not {count}"]
  return { count := lines.size, failures := missing ++ (problems.toList.take 20) ++
    if problems.size > 20 then [s!"and {problems.size - 20} more in {path}"] else [] }

/-- The return target clears bit zero, including when the address in `ra` is odd.
See the JALR instruction in https://docs.riscv.org/reference/isa/unpriv/rv32.html. -/
def checkReturn (address : Nat) : Result :=
  let r := write (fun _ => 0) 1 (.ofNat 32 address)
  match step [0x00008067#32] 0 r with
  | some (.exit e) => check s!"return target for {address}" (e.target == (.ofNat 32 (address - address % 2)))
  | _ => check s!"return did not exit for {address}" false

/-- Every processor can return to a multiple of four, and only some can return to other addresses. -/
def checkAligned (target : Nat) : Result :=
  let e : Exit := ⟨.ofNat 32 target, fun _ => 0⟩
  have : Decidable e.Aligned := by unfold Exit.Aligned; infer_instance
  check s!"whether every processor can return to {target}" (decide e.Aligned == (target % 4 == 0))

/-- The zero register stays zero even when the backing register map contains another value. -/
def checkZero : Result :=
  check "x0 always reads zero" (read (fun _ => 42#32) 0 == 0#32)

/-- A normal instruction advances by one instruction. -/
def checkAdvance : Result :=
  match step [0x00000013#32] 0 (fun _ => 0) with
  | some (.at index _) => check "step advances one instruction" (index == 1)
  | _ => check "step did not advance" false

/-- What the recordings do not show: where a return goes, `x0`, and which instruction comes next. -/
def direct : Result :=
  .all ([1, 3, 0xffffffff].map checkReturn ++
    [0, 1, 2, 3, 4, 0xfffffffc, 0xfffffffe].map checkAligned ++ [checkZero, checkAdvance])

def suite : Suite where
  name := "model against objdump, QEMU and Sail"
  run := return .all [
    ← file "Tests/data/decode.txt" 22000 checkDecode,
    ← file "Tests/data/execute.txt" 4200 checkExecute,
    ← file "Tests/data/execute-sail.txt" 4200 checkExecute,
    direct]

end Tests.ModelCheck
