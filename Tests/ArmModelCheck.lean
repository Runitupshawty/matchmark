/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Armv6M
import Std.Data.HashMap
import Std.Data.HashSet
import Tests.ModelCheck

set_option autoImplicit false
namespace Tests.ArmModelCheck
open Matchmark.Armv6M

def flags (n : Nat) : Flags := ⟨n / 8 % 2 == 1, n / 4 % 2 == 1, n / 2 % 2 == 1, n % 2 == 1⟩

/--
Run the instruction at `index` of `code` once and compare with the rest of a line: the flags, r0 to r14 before,
then the flags and r0 to r14 after.
-/
def compare (line : List Nat) (code : List (BitVec 16)) (aligned : Bool) (index : Nat) (rest : List Nat) :
    Option String := do
  let (f :: rest) := rest | some s!"unreadable line {line}"
  if rest.length != 31 then return s!"unreadable line {line}"
  let before := rest.take 15
  let outFlags := rest[15]!
  let after := rest.drop 16
  let w := code[index]?.getD 0
  let some _instr := decode w | some s!"{w}: instruction not covered"
  let s : State := ⟨fun r => .ofNat 32 (before[r.val]?.getD 0), flags f⟩
  match step code aligned index s with
  | some (.at next result) =>
    if next != index + 1 then some s!"{w}: goes to {next}" else
    if result.flags != flags outFlags then
      some s!"{w}: flags {repr result.flags}, QEMU {repr (flags outFlags)}"
    else
      let wrong ← (List.range 15).find? fun n =>
        result.regs (Fin.ofNat 15 n) != .ofNat 32 (after[n]?.getD 0)
      some s!"{w}: r{wrong} differs from QEMU"
  | _ => some s!"{w}: unexpected step"

/-- A line holds the instruction, the flags, r0 to r14 before, then the flags and r0 to r14 after. -/
def checkExecute : List Nat → Option String
  | line@(w :: rest) => compare line [.ofNat 16 w] false 0 rest
  | line => some s!"unreadable line {line}"

/--
A line holds the index of the load, the number of halfwords of code that starts at a multiple of four, the
halfwords, and then what `compare` reads.
-/
def checkLoad : List Nat → Option String
  | line@(index :: n :: rest) => compare line ((rest.take n).map (.ofNat 16)) true index (rest.drop n)
  | line => some s!"unreadable line {line}"

def checkReturn : List Nat → Option String
  | [lr, status, target] =>
    let s : State := ⟨fun r => if r.val == 14 then .ofNat 32 lr else 0, flags 0⟩
    match step [0x4770#16] false 0 s with
    | some (.exit e) => if status == 1 && e.target == .ofNat 32 target then none
                        else some s!"return {lr}: target disagrees with QEMU"
    | none => if status == 2 then none else some s!"return {lr}: fault disagrees with QEMU"
    | _ => some s!"return {lr}: unexpected step"
  | line => some s!"unreadable return line {line}"

/-- The flags and r0 to r14 at the start of a list, and the rest of the list. -/
def state : List Nat → Option (State × List Nat)
  | f :: rest =>
    if rest.length < 15 then none
    else some (⟨fun r => .ofNat 32 (rest[r.val]?.getD 0), flags f⟩, rest.drop 15)
  | [] => none

def sameState (a b : State) : Bool := a.flags == b.flags && (List.finRange 15).all fun r => a.regs r == b.regs r

/--
A line holds a branch, its place in the code, the number of halfwords of code, the flags, r0 to r14 before, then
the place where QEMU went on, the flags and r0 to r14 after. The other halfwords are `udf`.
-/
def checkBranch (line : List Nat) : Option String := do
  let w :: index :: length :: rest := line | some s!"unreadable line {line}"
  let some (before, place :: rest) := state rest | some s!"unreadable line {line}"
  let some (after, []) := state rest | some s!"unreadable line {line}"
  let code := (List.replicate length 0xde00#16).set index (.ofNat 16 w)
  match step code false index before with
  | some (.at next result) =>
    if next != place then some s!"{w}, flags {repr before.flags}: goes to {next}, in QEMU to {place}"
    else if sameState result after then none else some s!"{w}: changes registers or flags"
  | _ => some s!"{w}, flags {repr before.flags}: unexpected step"

/--
A line holds a `bx`, the flags, r0 to r14 before, 1 for a return or 2 for a fault, the address where the run went
on, then the flags and r0 to r14 after.
-/
def checkBx (line : List Nat) : Option String := do
  let w :: rest := line | some s!"unreadable line {line}"
  let some (before, status :: target :: rest) := state rest | some s!"unreadable line {line}"
  let some (after, []) := state rest | some s!"unreadable line {line}"
  match step [.ofNat 16 w] false 0 before with
  | some (.exit e) =>
    if status == 1 && e.target == .ofNat 32 target && sameState e.state after then none
    else some s!"{w}: the return disagrees with QEMU"
  | none => if status == 2 then none else some s!"{w}: QEMU returns"
  | _ => some s!"{w}: unexpected step"

/-- Every condition is recorded with all sixteen flags, and `bx` with an odd and an even address in each register
except `sp`, which is always even. -/
def branchRuns : IO Result := do
  let read (name : String) := do
    return (← IO.FS.lines s!"Tests/data/{name}").toList.map fun line => (line.splitOn " ").filterMap String.toNat?
  let branches ← read "arm-branch.txt"
  let returns ← read "arm-bx.txt"
  let conditions := (branches.filter (·[0]! < 0xe000)).map fun l => (l[0]! / 256 % 16, l[3]!)
  let registers := returns.map fun l => (l[0]! / 8 % 16, l[17]!)
  return .all [check "every condition is recorded with all flags" (conditions.eraseDups.length == 14 * 16),
    check "every register is recorded with odd and even addresses" (registers.eraseDups.length == 14 * 2 + 1)]

/-- Some mistakes show only with the smallest and the largest numbers. -/
def extremes : List Nat := [0, 1, 0xffffffff, 0x80000000, 0x7fffffff]

/-- The extreme numbers, and the amounts around 32 and 256 that a shift by a register also needs. -/
def amounts : List Nat := extremes ++ [31, 32, 33, 255, 256]

/-- What an instruction reads, and so which runs with extreme numbers it needs. -/
inductive Inputs
  /-- Two registers. The destination of MVNS, MOV and the extensions counts as the first one, although they do
  not read it. `carry` says that the result depends on C. -/
  | two (name : String) (x y : Reg) (carry : Bool)
  /-- A shift by a register: the number and the amount. -/
  | shift (name : String) (x amount : Reg)
  /-- One register and a constant that is part of the instruction. -/
  | constant (name : String) (x : Reg) (value : Nat) (carry : Bool)
  /-- Only a constant. -/
  | only (name : String) (value : Nat)
  | one (name : String) (x : Reg)
  /-- No number from a register: `nop`, and the load of a word behind the code, the branches and the returns, which
  have records of their own. -/
  | nothing

/-- Encodings with a register from r8 up count as operations of their own. -/
def high (name : String) (x y : Reg) : String :=
  if x.val < 8 && y.val < 8 then name else name ++ " with a register from r8 up"

/-- A constant may stand beside a second register or be added to the register itself. -/
def apart (name : String) (d n : LowReg) : String :=
  if d = n then name else name ++ " into another register"

/-- There is no catch-all case on purpose: a new instruction does not compile until it is listed here. -/
def inputs : Instr → Inputs
  | .adds _ n m => .two "adds" (low n) (low m) false
  | .subs _ n m => .two "subs" (low n) (low m) false
  | .ands d m => .two "ands" (low d) (low m) false
  | .eors d m => .two "eors" (low d) (low m) false
  | .orrs d m => .two "orrs" (low d) (low m) false
  | .bics d m => .two "bics" (low d) (low m) false
  | .mvns d m => .two "mvns" (low d) (low m) false
  | .adcs d m => .two "adcs" (low d) (low m) true
  | .sbcs d m => .two "sbcs" (low d) (low m) true
  | .bytes op d m => .two (reprStr op) (low d) (low m) false
  | .cmn n m => .two "cmn" (low n) (low m) false
  | .tst n m => .two "tst" (low n) (low m) false
  | .cmp n m => .two (high "cmp" n m) n m false
  | .mov d m => .two (high "mov" d m) d m false
  | .add d m => .two (high "add" d m) d m false
  | .lsls d m => .shift "lsls" (low d) (low m)
  | .lsrs d m => .shift "lsrs" (low d) (low m)
  | .asrs d m => .shift "asrs" (low d) (low m)
  | .rors d m => .shift "rors" (low d) (low m)
  | .addsConst d n i => .constant (apart "adds constant" d n) (low n) i.toNat false
  | .subsConst d n i => .constant (apart "subs constant" d n) (low n) i.toNat false
  | .cmpConst n i => .constant "cmp constant" (low n) i.toNat false
  | .lslsConst _ m a => .constant "lsls constant" (low m) a.toNat true
  | .lsrsConst _ m a => .constant "lsrs constant" (low m) a.toNat false
  | .asrsConst _ m a => .constant "asrs constant" (low m) a.toNat false
  | .movs _ i => .only "movs" i.toNat
  | .rsbs _ n => .one "rsbs" (low n)
  | .nop | .ldrPc .. | .branch .. | .jump _ | .bx _ => .nothing

/-- One run that has to be there. `carry` is `none` where C does not matter. -/
structure Run where
  name : String
  carry : Option Bool
  x : Nat
  y : Nat
  deriving BEq, Hashable

def carries (needed : Bool) : List (Option Bool) := if needed then [some false, some true] else [none]

/--
The runs that are needed, worked out from all instructions that `decode` gives: the names come from there, and so
do the constants, the smallest, 1 and the largest of each name.
-/
def needed : List Run := Id.run do
  let mut seen : Std.HashMap String Inputs := {}
  let mut ranges : Std.HashMap String (Nat × Nat) := {}
  for w in List.range 65536 do
    let some instr := decode (.ofNat 16 w) | continue
    match inputs instr with
    | .nothing => pure ()
    | i@(.two name ..) | i@(.shift name ..) | i@(.one name ..) => seen := seen.insert name i
    | i@(.constant name _ value _) | i@(.only name value) =>
      seen := seen.insert name i
      let (least, most) := ranges.getD name (value, value)
      ranges := ranges.insert name (min least value, max most value)
  let constants (name : String) : List Nat :=
    let (least, most) := ranges.getD name (0, 0)
    [least, 1, most].eraseDups
  let mut runs := []
  for (_, i) in seen.toList do
    match i with
    | .two name _ _ carry =>
      runs := runs ++ (carries carry).flatMap fun c => extremes.flatMap fun x => extremes.map (⟨name, c, x, ·⟩)
    | .shift name .. =>
      runs := runs ++ (carries true).flatMap fun c => extremes.flatMap fun x => amounts.map (⟨name, c, x, ·⟩)
    | .constant name _ _ carry =>
      runs := runs ++ (carries carry).flatMap fun c => extremes.flatMap fun x =>
        (constants name).map (⟨name, c, x, ·⟩)
    | .only name _ => runs := runs ++ (constants name).map (⟨name, none, 0, ·⟩)
    | .one name _ => runs := runs ++ extremes.map (⟨name, none, ·, 0⟩)
    | .nothing => pure ()
  return runs

/-- What a recorded line covers. A run of two registers counts only if they are different ones. -/
def covered (line : List Nat) : List Run :=
  match line with
  | w :: f :: before =>
    let value (r : Reg) := before[r.val]?.getD 0
    let c := (flags f).c
    let both (name : String) (x y : Nat) : List Run := [⟨name, none, x, y⟩, ⟨name, some c, x, y⟩]
    match (decode (.ofNat 16 w)).map inputs with
    | some (.two name x y _) | some (.shift name x y) => if x = y then [] else both name (value x) (value y)
    | some (.constant name x k _) => both name (value x) k
    | some (.only name k) => both name 0 k
    | some (.one name x) => both name (value x) 0
    | _ => []
  | _ => []

/-- Every run that `needed` lists is recorded. -/
def extremeRuns : IO Result := do
  let lines ← IO.FS.lines "Tests/data/arm-execute.txt"
  let recorded : Std.HashSet Run := lines.foldl (init := {}) fun all line =>
    (covered ((line.splitOn " ").filterMap String.toNat?)).foldl (init := all) (·.insert ·)
  let needed := needed
  let missing := needed.filter (!recorded.contains ·)
  let shown := (missing.take 10).map fun r => s!"{r.name} with {r.x} and {r.y}, C {r.carry}"
  return .all [check s!"{needed.length} runs with extreme numbers are needed" (needed.length > 1000),
    check s!"{missing.length} runs with extreme numbers are missing: {shown}" missing.isEmpty]

def suite : Suite where
  name := "Arm execution against QEMU"
  run _ := return .all [← extremeRuns, ← Tests.ModelCheck.file "Tests/data/arm-execute.txt" 8988 checkExecute,
    ← Tests.ModelCheck.file "Tests/data/arm-return.txt" 2 checkReturn,
    ← Tests.ModelCheck.file "Tests/data/arm-load.txt" 256 checkLoad,
    ← branchRuns, ← Tests.ModelCheck.file "Tests/data/arm-branch.txt" 256 checkBranch,
    ← Tests.ModelCheck.file "Tests/data/arm-bx.txt" 60 checkBx,
    check "return keeps address bit 1" ((checkReturn [3, 1, 2]).isNone)]
end Tests.ArmModelCheck
