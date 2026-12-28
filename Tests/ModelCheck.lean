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
def ops : Array Op := #[.add, .sub, .sll, .slt, .sltu, .xor, .srl, .sra, .or, .and,
  .mul, .mulh, .mulhsu, .mulhu, .div, .divu, .rem, .remu]

def branches : Array Branch := #[.eq, .ne, .lt, .ge, .ltu, .geu]
def loads : Array Load := #[.byte, .byteUnsigned, .half, .halfUnsigned, .word]
def stores : Array Store := #[.byte, .half, .word]

/-- A line of `decode.txt`: the word, and what objdump made of it. -/
def recorded : List Nat → Option (Word × Option Instr)
  | [w, kind, opIndex, rd, rs1, last] => do
    let reg (n : Nat) : Reg := .ofNat 5 n
    let op ← ops[opIndex]?
    let instr ← match kind with
      | 0 => some none
      | 1 => some (some (.reg op (reg rd) (reg rs1) (reg last)))
      | 2 => some (some (.imm op (reg rd) (reg rs1) (.ofNat 32 last)))
      | 3 => some (some (.lui (reg rd) (.ofNat 32 last)))
      | 4 => some (some .ret)
      | 5 => do
        let condition ← branches[opIndex]?
        some (some (.branch condition (reg rs1) (reg (last % 32)) (.ofNat 32 (last / 32))))
      | 6 => some (some (.jump (.ofNat 32 last)))
      | 7 => do
        let op ← loads[opIndex]?
        some (some (.load op (reg rd) (reg rs1) (.ofNat 32 last)))
      | 8 => do
        let op ← stores[opIndex]?
        some (some (.store op (reg rs1) (reg rd) (.ofNat 32 last)))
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
  | .branch .. | .jump .. | .load .. | .store .. => fun _ => 0
  | .ret => write (fun _ => 0) 1 x

def destination : Instr → Reg
  | .reg _ rd _ _ | .imm _ rd _ _ | .lui rd _ => rd
  | .branch .. | .jump .. | .load .. | .store .. | .ret => 0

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

/-- Read the encoded offset independently of the model's decoder. -/
def branchOffset (w : Nat) : Int :=
  let bit (n : Nat) := w / 2^n % 2
  let jump := w % 128 == 0x6f
  let value := if jump then
    bit 31 * 1048576 + (w / 4096 % 256) * 4096 + bit 20 * 2048 + (w / 2097152 % 1024) * 2
  else
    bit 31 * 4096 + bit 7 * 2048 + (w / 33554432 % 64) * 32 + (w / 256 % 16) * 2
  let modulus := if jump then 2097152 else 8192
  if value >= modulus / 2 then (value : Int) - modulus else value

/-- Compare the observed path and every register with one model step. -/
def checkBranchRecord : List Nat → Option String
  | [w, x, y, taken] => do
    let offset := branchOffset w
    let index : Nat := 1024
    let dest := ((index : Int) + offset / 4).toNat
    let code : List Encoded := List.replicate index (.word 0x13#32) ++ [.word (.ofNat 32 w)] ++
      List.replicate 1025 (.word 0x13#32)
    let rs1 : Reg := .ofNat 5 (w / 32768 % 32)
    let rs2 : Reg := .ofNat 5 (w / 1048576 % 32)
    let start := if w % 128 == 0x6f then (fun _ => 0) else
      write (write (fun _ => 0) rs1 (.ofNat 32 x)) rs2 (.ofNat 32 y)
    let expected := if taken == 1 then dest else index + 1
    if taken > 1 || offset % 4 != 0 then some s!"invalid branch record {w}"
    else match step code [] index ⟨start, fun _ => 0#8⟩ with
      | some (.at actual after) =>
        if actual == expected && (List.range 32).all (fun n =>
            read after.regs (.ofNat 5 n) == read start (.ofNat 5 n)) then none
        else some s!"branch {w} with {x} and {y}: step {actual}, expected {expected}, or registers changed"
      | _ => some s!"branch {w} with {x} and {y} did not step"
  | line => some s!"unreadable branch line {line}"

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

/-- `halves.txt` lists every halfword that is covered, and the model has to refuse all others. -/
def halvesFile : IO Result := do
  let readable ← file "Tests/data/halves.txt" 26713 fun line =>
    if (recorded line).isSome && line[0]?.any (· < 65536) then none else some s!"unreadable line {line}"
  let lines := (← IO.FS.lines "Tests/data/halves.txt").toList.filterMap fun l => do
    recorded (← (l.splitOn " ").mapM String.toNat?)
  let expected := lines.foldl (init := Array.replicate 65536 none) fun all (h, i) => all.set! h.toNat i
  let covered := (expected.filter (·.isSome)).size
  let problems := (List.range 65536).filterMap fun n =>
    let h : BitVec 16 := .ofNat 16 n
    if decodeHalf h = expected[n]! then none
    else some s!"{h.toHex}: objdump says {repr expected[n]!}, the model says {repr (decodeHalf h)}"
  return .all [readable, check s!"halves.txt covers {covered} halfwords" (covered == 26713),
    { count := 65536, failures := problems.take 20 }]

/-- Compare each compressed calculation with QEMU, using objdump's recorded instruction. -/
def halfRunsFile : IO Result := do
  let lines ← IO.FS.lines "Tests/data/halves.txt"
  let meanings := lines.toList.filterMap fun line => do
    recorded (← (line.splitOn " ").mapM String.toNat?)
  let expected := meanings.foldl (init := Array.replicate 65536 none) fun all (h, i) => all.set! h.toNat i
  file "Tests/data/halves-execute.txt" 2400 fun line => do
    let [half, x, y, result, next] := line | some s!"unreadable half run {line}"
    if half >= 65536 then some s!"invalid halfword {half}" else do
      let some i := expected[half]! | some s!"halfword {half} has no recorded meaning"
      let h : BitVec 16 := .ofNat 16 half
      let start := before i (.ofNat 32 x) (.ofNat 32 y)
      let wanted := write start (destination i) (.ofNat 32 result)
      if (Encoded.half h).size != next then some s!"halfword {half}: wrong next address {next}"
      else
        let some (.at 1 after) := step [.half h, .half 0x9002#16] [] 0 ⟨start, fun _ => 0#8⟩
          | some s!"halfword {half} did not step to the next instruction"
        if let some n := (List.range 32).find? fun n =>
            read after.regs (.ofNat 5 n) != read wanted (.ofNat 5 n) then
          some s!"halfword {half} with {x} and {y}: x{n} is {read after.regs (.ofNat 5 n)} in the model \
            and {read wanted (.ofNat 5 n)} in the recording"
        else none

/-- Check the memory decoding sample still covers each instruction and offset bit. -/
def decodeFile : IO Result := do
  let lines ← IO.FS.lines "Tests/data/decode.txt"
  let parsed := lines.toList.filterMap fun l => (l.splitOn " ").mapM String.toNat?
  let mut failures := []
  for (kind, names) in [(7, ["lb", "lbu", "lh", "lhu", "lw"]),
      (8, ["sb", "sh", "sw"])] do
    for (name, op) in names.zipIdx do
      let cases := parsed.filter fun row => row[1]? == some kind && row[2]? == some op
      if cases.length < 200 then failures := failures ++ [s!"{name}: only {cases.length} words"]
      for bit in List.range 12 do
        let set := cases.any fun row => ((row[5]?.getD 0) / 2^bit) % 2 == 1
        let clear := cases.any fun row => ((row[5]?.getD 0) / 2^bit) % 2 == 0
        unless set && clear do failures := failures ++ [s!"{name}: offset bit {bit} not varied"]
  for (opcode, funct3s) in [(3, [3, 6, 7]), (35, [3, 4, 5, 6, 7])] do
    for funct3 in funct3s do
      let cases := parsed.filter fun row => match row with
        | w :: kind :: _ => w % 128 == opcode && w / 4096 % 8 == funct3 && kind == 0
        | _ => false
      if cases.length < 200 then
        failures := failures ++ [s!"opcode {opcode}, funct3 {funct3}: only {cases.length} refused words"]
  let checked ← file "Tests/data/decode.txt" 28488 checkDecode
  return { checked with failures := failures ++ checked.failures }

/-- Count each instruction and each observed outcome as well as checking every run. -/
def branchFile : IO Result := do
  let lines ← IO.FS.lines "Tests/data/branches.txt"
  let parsed := lines.toList.filterMap fun l => (l.splitOn " ").mapM String.toNat?
  let mut failures := []
  for (opcode, funct3, name) in [(99, 0, "beq"), (99, 1, "bne"), (99, 4, "blt"),
      (99, 5, "bge"), (99, 6, "bltu"), (99, 7, "bgeu"), (111, 0, "j")] do
    let cases := parsed.filter fun row => match row with
      | [w, _, _, _] => w % 128 == opcode && (opcode == 111 || w / 4096 % 8 == funct3)
      | _ => false
    let taken := cases.filter fun row => row[3]? == some 1
    let notTaken := cases.filter fun row => row[3]? == some 0
    if cases.length != 256 || (opcode == 99 && (taken.length < 50 || notTaken.length < 50)) ||
        (opcode == 111 && taken.length != 256) then
      failures := failures ++ [s!"{name}: {cases.length} runs, {taken.length} taken, {notTaken.length} not taken"]
  let checked ← file "Tests/data/branches.txt" 1792 checkBranchRecord
  return { checked with failures := failures ++ checked.failures }

/-- The fields of a recorded load or store, read without the model's decoder. -/
structure Access where
  store : Bool
  funct3 : Nat
  rd : Nat
  rs1 : Nat
  rs2 : Nat
  offset : Int

def Access.of (w : Nat) : Access :=
  let store := w % 128 == 0x23
  let raw := if store then w / 33554432 * 32 + w / 128 % 32 else w / 1048576
  { store, funct3 := w / 4096 % 8, rd := w / 128 % 32, rs1 := w / 32768 % 32, rs2 := w / 1048576 % 32,
    offset := if raw < 2048 then (raw : Int) else (raw : Int) - 4096 }

def Access.size (a : Access) : Nat := 2 ^ (a.funct3 % 4)

/-- The byte with this number in a recorded run of bytes. The lowest comes first. -/
def byteOf (bytes j : Nat) : Nat := bytes / 2 ^ (8 * j) % 256

/-- Compare a memory run with the model, including the bytes around its window. -/
def checkMemory (code : List Encoded) (access : Access) (w window base value before after result : Nat) :
    Option String := do
  let start : Regs := fun r =>
    if r = .ofNat 5 access.rs1 then .ofNat 32 base
    else if access.store && r != 0#5 && r = .ofNat 5 access.rs2 then .ofNat 32 value
    else .ofNat 32 (0x5a000000 + r.toNat * 0x10101)
  let bytes (recorded : Nat) : Mem := fun a =>
    let j := (a - .ofNat 32 window).toNat
    if j < 16 then .ofNat 8 (byteOf recorded j) else 0xc3#8
  let parts : List Region := [⟨.ofNat 32 window, 16, access.store⟩]
  let expected := if access.store then start
    else write start (.ofNat 5 access.rd) (.ofNat 32 result)
  let some (.at 1 s) := step code parts 0 ⟨start, bytes before⟩
    | some s!"memory run {w} with base {base}: the model did not step"
  if let some n := (List.range 32).find? fun n =>
      read s.regs (.ofNat 5 n) != read expected (.ofNat 5 n) then
    some s!"memory run {w} with base {base}: x{n} is {read s.regs (.ofNat 5 n)} in the model \
      and {read expected (.ofNat 5 n)} in the recording"
  else if let some a := ((List.range 32).map fun n => .ofNat 32 (window + n) - 8#32).find?
      fun a => s.mem a != bytes after a then
    some s!"memory run {w} with base {base}: the byte at {a} is {s.mem a} in the model \
      and {bytes after a} in the recording"
  else none

/-- Compare a recorded 32-bit load or store. -/
def checkMemoryRecord : List Nat → Option String
  | [w, window, base, value, before, after, result] =>
    checkMemory [.word (.ofNat 32 w)] (Access.of w) w window base value before after result
  | line => some s!"unreadable memory line {line}"

/-- Compare compressed memory runs using objdump's recorded operands. -/
def halfMemoryFile : IO Result := do
  let source ← IO.FS.lines "Tests/data/halves.txt"
  let rows := source.toList.filterMap fun line => (line.splitOn " ").mapM String.toNat?
  let fieldsByHalf := rows.foldl (init := Array.replicate 65536 none) fun all row =>
    match row with
    | h :: _ => if h < 65536 then all.set! h (some row) else all
    | _ => all
  let meanings := rows.filterMap recorded
  let expected := meanings.foldl (init := Array.replicate 65536 none) fun all (h, i) => all.set! h.toNat i
  let records ← IO.FS.lines "Tests/data/halves-memory.txt"
  let runs := records.toList.filterMap fun line => (line.splitOn " ").mapM String.toNat?
  let mut failures := []
  for (quadrant, funct3, name, limit) in [(0, 2, "c.lw", 124), (0, 6, "c.sw", 124),
      (2, 2, "c.lwsp", 252), (2, 6, "c.swsp", 252)] do
    let matching := runs.filterMap fun row => do
      let h ← row[0]?
      if h % 4 != quadrant || h / 8192 % 8 != funct3 then none else do
        let fields ← fieldsByHalf[h]? |>.join
        some fields
    for offset in [0, limit] ++ (List.range (if limit == 124 then 5 else 6)).map (fun n => 2 ^ (n + 2)) do
      unless matching.any (fun row => row[5]? == some offset) do
        failures := failures ++ [s!"{name}: offset {offset} not tried"]
    if name == "c.lw" && !matching.any (fun row => row[3]? == row[4]?) then
      failures := failures ++ [s!"{name}: base is never destination"]
    if name == "c.swsp" then
      for reg in [0, 2] do
        unless matching.any (fun row => row[3]? == some reg) do
          failures := failures ++ [s!"{name}: x{reg} is never stored"]
  let checked ← file "Tests/data/halves-memory.txt" 640 fun line => do
    let [half, window, base, value, before, after, result, next] := line
      | some s!"unreadable half memory run {line}"
    if half >= 65536 then some s!"invalid halfword {half}" else do
      let some instr := expected[half]! | some s!"halfword {half} has no recorded meaning"
      let h : BitVec 16 := .ofNat 16 half
      if (Encoded.half h).size != next then some s!"halfword {half}: wrong next address {next}" else do
        let some access := (match instr with
          | .load _ rd rs1 _ => some { store := false, funct3 := 2, rd := rd.toNat,
                                        rs1 := rs1.toNat, rs2 := 0, offset := 0 }
          | .store _ rs1 rs2 _ => some { store := true, funct3 := 2, rd := 0,
                                         rs1 := rs1.toNat, rs2 := rs2.toNat, offset := 0 }
          | _ => none)
          | some s!"halfword {half} is not a recorded load or store"
        checkMemory [.half h, .half 0x9002#16] access half window base value before after result
  return { checked with failures := failures ++ checked.failures }

/-- The byte width recorded by an instruction's low bits. -/
def recordedWidth (w : Nat) : Nat := if w % 4 == 3 then 4 else 2

/-- Find an instruction beginning at a recorded byte without using the processor model. -/
def recordedIndex (code : List Nat) (byte : Nat) : Option Nat :=
  (code.zipIdx.find? fun (_, i) => ((code.take i).map recordedWidth).sum == byte).map Prod.snd

/-- The branch kind, read from its encoding. -/
def recordedBranchKind (w : Nat) : Option Nat :=
  if w % 4 != 3 then
    match w / 8192 % 8 with
    | 6 => some 0 | 7 => some 1 | 5 => some 2 | _ => none
  else if w % 128 == 111 then some 9
  else if w % 128 == 99 then
    match w / 4096 % 8 with
    | 0 => some 3 | 1 => some 4 | 4 => some 5 | 5 => some 6 | 6 => some 7 | 7 => some 8 | _ => none
  else none

/-- The signed offset of a recorded compressed branch or jump. -/
def compressedBranchOffset (w : Nat) (jump : Bool) : Int :=
  let bit (n : Nat) := w / 2^n % 2
  let v := if jump then bit 12 * 2048 + bit 11 * 16 + (w / 512 % 4) * 256 + bit 8 * 1024 +
      bit 7 * 64 + bit 6 * 128 + (w / 8 % 8) * 2 + bit 2 * 32
    else bit 12 * 256 + (w / 1024 % 4) * 8 + (w / 32 % 4) * 64 + (w / 8 % 4) * 2 + bit 2 * 32
  let modulus := if jump then 4096 else 512
  if v >= modulus / 2 then (v : Int) - modulus else v

/-- Compare one mixed-width branch with the recorded trap location and registers. -/
def checkHalfBranch : List Nat → Option String
  | index :: x :: y :: byte :: code => do
    let some w := code[index]? | some s!"branch index {index} is outside the piece"
    let some kind := recordedBranchKind w | some s!"invalid recorded branch {w}"
    let some expected := recordedIndex code byte | some s!"branch {w}: no instruction at byte {byte}"
    let jump := kind == 2 || kind == 9
    let rs1 := if jump then 0 else if kind < 2 then 8 + w / 128 % 8 else w / 32768 % 32
    let rs2 := if kind < 3 || jump then 0 else w / 1048576 % 32
    let start : Regs := fun r =>
      if r.toNat == rs1 then .ofNat 32 x
      else if r.toNat == rs2 && rs2 != 0 then .ofNat 32 y
      else .ofNat 32 (0x5a000000 + r.toNat * 0x10101)
    let instructions := code.map fun n => if n % 4 == 3 then Encoded.word (.ofNat 32 n)
      else Encoded.half (.ofNat 16 n)
    match step instructions [] index ⟨start, fun _ => 0#8⟩ with
    | some (.at actual after) =>
      if actual == expected && (List.range 32).all (fun n =>
          read after.regs (.ofNat 5 n) == read start (.ofNat 5 n)) then none
      else some s!"branch {w} with {x} and {y}: step {actual}, expected {expected}, or registers changed"
    | _ => some s!"branch {w} with {x} and {y}: no step, expected {expected}"
  | line => some s!"unreadable half branch line {line}"

/-- Compare every run and check each branch kind, direction and conditional outcome. -/
def halfBranchFile : IO Result := do
  let lines ← IO.FS.lines "Tests/data/halves-branches.txt"
  let runs := lines.toList.filterMap fun line => (line.splitOn " ").mapM String.toNat?
  let mut failures := []
  for kind in List.range 10 do
    let cases := runs.filterMap fun row => do
      let index ← row[0]?
      let byte ← row[3]?
      let code := row.drop 4
      let w ← code[index]?
      if recordedBranchKind w != some kind then none else
        let offset := if kind < 3 then compressedBranchOffset w (kind == 2) else branchOffset w
        let next := ((code.take (index + 1)).map recordedWidth).sum
        some (decide (offset < 0), byte != next)
    if cases.length < 64 then failures := failures ++ [s!"branch kind {kind}: only {cases.length} runs"]
    for backward in [false, true] do
      let directed := cases.filter fun c => c.1 == backward
      if directed.isEmpty then failures := failures ++ [s!"branch kind {kind}: missing direction {backward}"]
      if kind != 2 && kind != 9 then
        for taken in [false, true] do
          unless directed.any (fun c => c.2 == taken) do
            failures := failures ++ [s!"branch kind {kind}: direction {backward}, outcome {taken} missing"]
  let checked ← file "Tests/data/halves-branches.txt" 960 checkHalfBranch
  return { checked with failures := failures ++ checked.failures }

/-- The same recorded instruction with its address moved off a multiple of its size. QEMU allows
this and the model does not cover it, so these are not recorded and the model has to refuse them. -/
def checkUnaligned : List Nat → Option String
  | w :: window :: base :: _ => do
    let access := Access.of w
    let parts : List Region := [⟨.ofNat 32 window, 16, access.store⟩]
    let moved := (List.range (access.size - 1)).find? fun n =>
      (step [.word (.ofNat 32 w)] parts 0 ⟨fun _ => .ofNat 32 (base + n + 1), fun _ => 0#8⟩).isSome
    moved.map fun n => s!"memory run {w}: the model covers an address {n + 1} past a multiple of \
      {access.size}"
  | line => some s!"unreadable memory line {line}"

/-- Count what the recorded loads and stores try, as well as checking every run. -/
def memoryFile : IO Result := do
  let lines ← IO.FS.lines "Tests/data/memory.txt"
  let parsed := lines.toList.filterMap fun l => (l.splitOn " ").mapM String.toNat?
  let mut failures := []
  for (opcode, funct3, name) in [(3, 0, "lb"), (3, 4, "lbu"), (3, 1, "lh"), (3, 5, "lhu"),
      (3, 2, "lw"), (35, 0, "sb"), (35, 1, "sh"), (35, 2, "sw")] do
    let cases := parsed.filterMap fun row => match row with
      | [w, window, base, value, before, _, _] =>
        if w % 128 == opcode && w / 4096 % 8 == funct3 then
          let access := Access.of w
          let k := (((base : Int) + access.offset - window) % 4294967296).toNat
          -- the bytes that the instruction moves
          some (access, if access.store then value else before / 2 ^ (8 * k))
        else none
      | _ => none
    if cases.length < 200 then failures := failures ++ [s!"{name}: only {cases.length} runs"]
    for offset in [(-2048 : Int), -1, 0, 1, 2047] do
      unless cases.any (·.1.offset == offset) do
        failures := failures ++ [s!"{name}: offset {offset} not tried"]
    for j in List.range (2 ^ (funct3 % 4)) do
      for bit in [0, 1] do
        unless cases.any (fun c => byteOf c.2 j / 128 == bit) do
          failures := failures ++ [s!"{name}: byte {j} never has {bit} as its highest bit"]
    if opcode == 3 && !cases.any (·.1.rd == 0) then
      failures := failures ++ [s!"{name}: never loads into x0"]
  let checked ← file "Tests/data/memory.txt" 2048 checkMemoryRecord
  let refused ← file "Tests/data/memory.txt" 2048 checkUnaligned
  return .all [{ checked with failures := failures ++ checked.failures }, refused]

/-- The return target clears bit zero, including when the address in `ra` is odd.
See the JALR instruction in https://docs.riscv.org/reference/isa/unpriv/rv32.html. -/
def checkReturn (address : Nat) : Result :=
  let r := write (fun _ => 0) 1 (.ofNat 32 address)
  match step [0x00008067#32] [] 0 ⟨r, fun _ => 0#8⟩ with
  | some (.exit e) => check s!"return target for {address}" (e.target == (.ofNat 32 (address - address % 2)))
  | _ => check s!"return did not exit for {address}" false

/-- Every processor can return to a multiple of four, and only some can return to other addresses. -/
def checkAligned (target : Nat) : Result :=
  let e : Exit := ⟨.ofNat 32 target, fun _ => 0, fun _ => 0⟩
  have : Decidable e.Aligned := by unfold Exit.Aligned; infer_instance
  check s!"whether every processor can return to {target}" (decide e.Aligned == (target % 4 == 0))

/-- The zero register stays zero even when the backing register map contains another value. -/
def checkZero : Result :=
  check "x0 always reads zero" (read (fun _ => 42#32) 0 == 0#32)

/-- A normal instruction advances by one instruction. -/
def checkAdvance : Result :=
  match step [0x00000013#32] [] 0 ⟨fun _ => 0, fun _ => 0⟩ with
  | some (.at index _) => check "step advances one instruction" (index == 1)
  | _ => check "step did not advance" false

/-- Branches compare signed and unsigned values, and never change registers. -/
def checkBranch (funct3 : Nat) (x y : Word) (expected : Nat) : Result :=
  let w : Word := .ofNat 32 (0x00b50463 + funct3 * 4096)
  let r := write (write (fun _ => 99#32) 10 x) 11 y
  match step [w, 0x13#32, 0x13#32] [] 0 ⟨r, fun _ => 0#8⟩ with
  | some (.at index after) =>
    check s!"branch {funct3}, {x}, {y}" (index == expected &&
      (List.range 32).all fun n => read after.regs (.ofNat 5 n) == read r (.ofNat 5 n))
  | _ => check s!"branch {funct3} did not step" false

/-- Targets must be aligned instruction starts inside the list. -/
def checkTarget (code : List Encoded) (index : Nat) (expected : Option Nat) : Result :=
  let actual := match step code [] index ⟨fun _ => 0, fun _ => 0⟩ with
    | some (.at n _) => some n
    | _ => none
  check s!"target at {index}: {actual}, expected {expected}" (actual == expected)

/-- Instructions of both sizes, and the byte at which each one starts. -/
def mixed : List Encoded × List Int :=
  ([0x0001#16, 0x00000013#32, 0x0001#16, 0x0001#16, 0x00000013#32, 0x00000013#32, 0x8082#16],
    [0, 2, 6, 8, 10, 14, 18])

/-- From every instruction, a branch leads to every start and to nothing else, wherever it points. -/
def checkMixed : List Result :=
  mixed.2.zipIdx.flatMap fun (start, index) => (List.range 60).map fun (n : Nat) =>
    let byte : Int := (n : Int) - 20
    let actual := target mixed.1 index (.ofInt 32 (byte - start))
    check s!"byte {byte} from {start}: {actual}" (actual == mixed.2.idxOf? byte)

/-- What the recordings do not show: where a return goes, `x0`, and which instruction comes next. -/
def direct : Result :=
  .all (checkMixed ++ [1, 3, 0xffffffff].map checkReturn ++
    [0, 1, 2, 3, 4, 0xfffffffc, 0xfffffffe].map checkAligned ++ [checkZero, checkAdvance,
     checkBranch 0 1 1 2, checkBranch 0 1 2 1,
     checkBranch 4 0x80000000 0x7fffffff 2, checkBranch 5 0x80000000 0x7fffffff 1,
     checkBranch 6 0x80000000 0x7fffffff 1, checkBranch 7 0x80000000 0x7fffffff 2,
     checkBranch 4 1 1 1, checkBranch 5 1 1 2,
     checkBranch 6 1 1 1, checkBranch 7 1 1 2,
     checkTarget [0x0000006f#32] 0 (some 0),
     checkTarget [0x00001463#32] 0 (some 1),
     checkTarget [0x00001163#32] 0 (some 1),
     checkBranch 1 1 2 2, checkBranch 1 1 1 1,
     checkBranch 4 0xffffffff 1 2, checkBranch 4 1 0xffffffff 1,
     checkBranch 5 1 0xffffffff 2, checkBranch 5 0xffffffff 1 1,
     checkBranch 6 1 0xffffffff 2, checkBranch 6 0xffffffff 1 1,
     checkBranch 7 0xffffffff 1 2, checkBranch 7 1 0xffffffff 1,
     checkTarget [0xffdff06f#32] 0 none,
     checkTarget [0x00c0006f#32, 0x13#32, 0x13#32] 0 none,
     checkTarget [0x0020006f#32, 0x13#32] 0 none,
     checkTarget [0x13#32, 0xffdff06f#32] 1 (some 0),
     checkTarget [0x0080006f#32, 0x13#32, 0x13#32] 0 (some 2),
     checkTarget [0xfeb50ee3#32] 0 none,
     checkTarget [0x00b50663#32, 0x13#32, 0x13#32] 0 none,
     checkTarget [0x00b50163#32, 0x13#32] 0 none,
     checkTarget [0x13#32, 0xfeb50ee3#32] 1 (some 0),
     -- `c.j .` and `c.j .+4`, `beqz a0, .+4` as `c.beqz`, and a 32-bit jump back over a 16-bit instruction
     checkTarget [0xa001#16] 0 (some 0),
     checkTarget [0xa011#16, 0x0001#16, 0x0001#16] 0 (some 2),
     checkTarget [0xa011#16, 0x13#32, 0x0001#16] 0 none,
     checkTarget [0xc111#16, 0x0505#16, 0x8082#16] 0 (some 2),
     checkTarget [0xc111#16, 0x00150513#32, 0x8082#16] 0 none,
     checkTarget [0x0001#16, 0xfffff06f#32] 1 (some 0),
     checkTarget [0x13#32, 0xfffff06f#32] 1 none])

/-- `op a0, a0, a1` for the operation of the M extension with this `funct3`. -/
def wordM (funct3 : Nat) : Word := .ofNat 32 (0x02b50533 + funct3 * 4096)

/--
What the RISC-V manual says about the M extension, in numbers worked out by hand: `funct3`, both inputs and
the result. See https://docs.riscv.org/reference/isa/unpriv/m-st-ext.html.
-/
def manualM : List (Nat × Word × Word × Word) := [
  -- the lower half of a product is the same with and without signs
  (0, 0x00010001#32, 0x00010001#32, 0x00020001#32), (0, 0xffffffff#32, 7#32, 0xfffffff9#32),
  -- -1 times -1, and as unsigned numbers (2^32 - 1)^2 = 2^64 - 2^33 + 1
  (1, 0xffffffff#32, 0xffffffff#32, 0#32), (3, 0xffffffff#32, 0xffffffff#32, 0xfffffffe#32),
  -- only the first number has a sign: -1 times 2^32 - 1, and then 1 times the same
  (2, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32), (2, 1#32, 0xffffffff#32, 0#32),
  (1, 0x80000000#32, 0x80000000#32, 0x40000000#32), (2, 0x80000000#32, 0x80000000#32, 0xc0000000#32),
  -- division rounds towards zero, and the remainder has the sign of the first number
  (4, 0xfffffff9#32, 2#32, 0xfffffffd#32), (6, 0xfffffff9#32, 2#32, 0xffffffff#32),
  (4, 7#32, 0xfffffffe#32, 0xfffffffd#32), (6, 7#32, 0xfffffffe#32, 1#32),
  (4, 0xfffffff9#32, 0xfffffffe#32, 3#32), (6, 0xfffffff9#32, 0xfffffffe#32, 0xffffffff#32),
  (5, 0xfffffff9#32, 2#32, 0x7ffffffc#32), (7, 0xfffffff9#32, 2#32, 1#32),
  -- by zero: all bits set, and the first number
  (4, 7#32, 0#32, 0xffffffff#32), (4, 0xfffffff9#32, 0#32, 0xffffffff#32), (4, 0#32, 0#32, 0xffffffff#32),
  (5, 7#32, 0#32, 0xffffffff#32), (6, 0xfffffff9#32, 0#32, 0xfffffff9#32), (7, 7#32, 0#32, 7#32),
  -- the smallest number divided by -1, which is an ordinary division without signs
  (4, 0x80000000#32, 0xffffffff#32, 0x80000000#32), (6, 0x80000000#32, 0xffffffff#32, 0#32),
  (5, 0x80000000#32, 0xffffffff#32, 0#32), (7, 0x80000000#32, 0xffffffff#32, 0x80000000#32)]

/-- The M extension without the recordings, and which words belong to it. -/
def multiplyAndDivide : Result :=
  .all <| manualM.map (fun (funct3, x, y, expected) =>
    let r := write (write (fun _ => 0) 10 x) 11 y
    let result := match step [wordM funct3] [] 0 ⟨r, fun _ => 0#8⟩ with
      | some (.at 1 after) => some (read after.regs 10)
      | _ => none
    check s!"{(wordM funct3).toHex} with {x} and {y}: {result}" (result == some expected)) ++
  (List.range 8).map (fun funct3 =>
    check s!"{(wordM funct3).toHex} needs the M extension" (Encoded.word (wordM funct3)).needsM) ++
  -- the same fields with a constant, or in the instructions for 64-bit processors, are something else
  (List.range 8).map (fun funct3 =>
    let others := [wordM funct3 ^^^ 0x20#32, wordM funct3 ^^^ 0x08#32]
    check s!"neighbors of {(wordM funct3).toHex}" <| others.all fun w =>
      !(Encoded.word w).needsM && !(decode w matches some (.reg ..)) && (funct3 % 4 != 1 || decode w == none)) ++
  [check "ordinary instructions do not need the M extension" <|
    ([0x00b50533#32, 0x40b50533#32, 0x00b55533#32, 0x00008067#32, 0#32] : List Word).all
      fun w => !(Encoded.word w).needsM,
    check "no 16-bit instruction needs the M extension" <|
      (List.range 65536).all fun n => !(Encoded.half (.ofNat 16 n)).needsM]

/-- The numbers in each line of a recorded file. -/
def numbers (path : System.FilePath) : IO (List (List Nat)) :=
  return (← IO.FS.lines path).toList.filterMap fun l => (l.splitOn " ").mapM String.toNat?

/-- Whether the recordings have enough of each instruction of the M extension, and its special cases. -/
def multiplyAndDivideSample : IO Result := do
  let words ← numbers "Tests/data/decode.txt"
  let runs ← numbers "Tests/data/execute.txt"
  let sail ← numbers "Tests/data/execute-sail.txt"
  return .all <| (List.range 8).map fun funct3 =>
    let mine (w : Nat) := w % 128 == 0x33 && w / 2 ^ 25 == 1 && w / 4096 % 8 == funct3
    let count := words.countP fun
      | w :: 1 :: op :: _ => mine w && op == 10 + funct3
      | _ => false
    let enough (runs : List (List Nat)) := runs.countP (fun row => mine (row.headD 0)) ≥ 200 &&
      -- two registers other than x0, so that the inputs are what the line says
      [(7, 0), (0x80000000, 0), (0x80000000, 0xffffffff)].all fun (x, y) => runs.any fun
        | [w, a, b, _] => mine w && a == x && b == y && w / 128 % 32 != 0 && w / 2 ^ 15 % 32 != 0 &&
            w / 2 ^ 20 % 32 != 0 && w / 2 ^ 15 % 32 != w / 2 ^ 20 % 32
        | _ => false
    check s!"funct3 {funct3} of the M extension: {count} words, and enough runs"
      (count ≥ 200 && enough runs && enough sail)

/-- The instruction word of a recorded run with zeros in place of its registers, and the inputs that it reads. Only
for runs that show what the operation makes of its inputs: no register is x0, and the inputs are in two of them. -/
def visible : List Nat → Option (List Nat)
  | [w, x, y, _] =>
    let (rd, rs1, rs2) := (w / 2 ^ 7 % 32, w / 2 ^ 15 % 32, w / 2 ^ 20 % 32)
    if rd == 0 then none
    else if w % 128 == 0x37 then some [w - rd * 2 ^ 7]
    else if rs1 == 0 then none
    else if w % 128 == 0x13 then some [w - rd * 2 ^ 7 - rs1 * 2 ^ 15, x]
    else if w % 128 == 0x33 && rs2 != 0 && rs1 != rs2 then
      some [w - rd * 2 ^ 7 - rs1 * 2 ^ 15 - rs2 * 2 ^ 20, x, y]
    else none
  | _ => none

/-- The runs that the recordings need, as `visible` gives them: every pair of 0, 1, -1 and the smallest and largest
signed numbers for each operation, and the constants at both ends of their range. -/
def edges : List (List Nat) :=
  let numbers := [0, 1, 0xffffffff, 0x80000000, 0x7fffffff]
  let word (opcode funct3 top : Nat) := opcode + funct3 * 2 ^ 12 + top * 2 ^ 20
  -- `sub`, `sra` and `srai` have 0x400 in the upper 12 bits
  let pairs := [(0, 0), (0, 0x400), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (5, 0x400), (6, 0), (7, 0)].flatMap
    fun (funct3, top) => numbers.flatMap fun x => numbers.map fun y => [word 0x33 funct3 top, x, y]
  let shifts := [(1, 0), (5, 0), (5, 0x400)].flatMap fun (funct3, top) =>
    [0, 1, 31].flatMap fun amount => numbers.map fun x => [word 0x13 funct3 (top + amount), x]
  -- each constant with the numbers next to it
  let constants := [0, 2, 3, 4, 6, 7].flatMap fun funct3 => [0, 1, -1, 2047, -2048].flatMap fun (constant : Int) =>
    let low (bits : Nat) (n : Int) := (n % 2 ^ bits).toNat
    (numbers ++ [constant - 1, constant, constant + 1].map (low 32)).map fun x => [word 0x13 funct3 (low 12 constant), x]
  let upper := [0, 1, 0x7ffff, 0x80000, 0xfffff].map fun constant => [0x37 + constant * 2 ^ 12]
  pairs ++ shifts ++ constants ++ upper

/-- Whether both recordings have the runs with extreme numbers, in registers that show the result. -/
def edgeSample : IO Result := do
  let mut results := []
  for path in ["Tests/data/execute.txt", "Tests/data/execute-sail.txt"] do
    let runs := (← numbers path).filterMap visible
    let missing := edges.filter (!runs.contains ·)
    results := check s!"{path} lacks {missing.length} runs, such as {missing.take 3}" missing.isEmpty :: results
  return .all results

def suite : Suite where
  name := "model against objdump, QEMU and Sail"
  run _ := return .all [
    ← decodeFile,
    ← halvesFile,
    ← halfRunsFile,
    ← halfMemoryFile,
    ← halfBranchFile,
    ← file "Tests/data/execute.txt" 6688 checkExecute,
    ← file "Tests/data/execute-sail.txt" 6688 checkExecute,
    ← multiplyAndDivideSample,
    ← edgeSample,
    multiplyAndDivide,
    ← branchFile,
    ← memoryFile,
    direct]

end Tests.ModelCheck
