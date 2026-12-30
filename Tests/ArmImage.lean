/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.ArmImage
import Matchmark.Prove.ArmRun
import Matchmark.Prove.Run
import Matchmark.Trusted.ClaimFile
import Tests.Different
import Tests.Samples
import Tests.Suite

/-! Arm code and its image are run on both processor models and have to end in the same way. -/

set_option autoImplicit false

namespace Tests.ArmImage

open Matchmark Prove Matchmark.Prove.ArmImage
open Armv6M (Flag Flags)
open Tests.Different (pick)

/-! ### One run on both models -/

def flags (n : Nat) : Flags := ⟨n / 8 % 2 == 1, n / 4 % 2 == 1, n / 2 % 2 == 1, n % 2 == 1⟩

/-- The most steps that a run of an image gets. -/
def imageSteps : Nat := 4000

/-- So many Arm steps have at most `imageSteps` lines. -/
def armSteps : Nat := 100

/--
Whether an image ends with what the Arm code ends with, in the way that `returns_of_image` says. `last` says whether
the flags count.
-/
def sameEnd (last : Bool) (e : RV32.Exit) (a : Armv6M.Exit) : Bool :=
  e.target == a.target && ((List.finRange 15).all fun i => RV32.read e.regs (Sat.Arm.place i) == a.state.regs i) &&
    (!last || [Flag.n, .z, .c, .v].all fun f =>
      RV32.read e.regs (Sat.Arm.flagPlace f) == Sat.Arm.flagWord f (f.read a.state.flags))

/-- What the two models do from halfword `index` on. -/
inductive Outcome
  /-- both return in the same way -/
  | same
  /-- neither returns -/
  | neither
  | different
  deriving BEq

/--
Runs Arm code and its image from the same state. An image whose target is even counts as one that does not return,
because the Arm model has no such return.
-/
def compare (img : Image) (code : List (BitVec 16)) (aligned last : Bool) (index : Nat) (s : Armv6M.State) : Outcome :=
  let first := (img.places[index]?.bind id).getD img.code.length
  let image := (runFor img.code [] imageSteps first ⟨Sat.Arm.registers s, fun _ => 0#8⟩).filter fun e =>
    (RV32.read e.regs 1#5).getLsbD 0
  match image with
  -- each Arm step has at least one line
  | some e => match armRun code aligned imageSteps index s with
    | some a => if sameEnd last e a then .same else .different
    | none => .different
  | none => if (armRun code aligned armSteps index s).isNone then .neither else .different

/-! ### Every halfword -/

/-- All halfwords that the model covers. -/
def covered : Array (BitVec 16) :=
  ((List.range 65536).map (BitVec.ofNat 16)).toArray.filter fun w => (Armv6M.decode w).isSome

def pickWord32 : StateM Nat Armv6M.Word := do
  match ← pick 3 with
  | 0 => return [0#32, 1#32, 2#32, 31#32, 32#32, 33#32, 0x7ff#32, 0x800#32, 0xfffff800#32, 0x7fffffff#32, 0x80000000#32,
      0xffffffff#32][← pick 12]!
  | _ => return BitVec.ofNat 16 (← pick (2 ^ 16)) ++ BitVec.ofNat 16 (← pick (2 ^ 16))

/-- A state where a register that code can return through is most often odd. -/
def pickState : StateM Nat Armv6M.State := do
  let values := (← (List.range 15).mapM fun _ => pickWord32).toArray
  let lr := values[14]! ||| (if (← pick 8) = 0 then 0#32 else 1#32)
  let values := values.set! 14 lr
  return ⟨fun i => values[i.val]!, flags (← pick 16)⟩

/--
Each halfword, before a return and a word that a load can read. The image has a place for it exactly if the model
covers it, and does the same. The flags count for every other one. `part` is a part of all halfwords, below 8.
-/
def halfwords (part : Nat) : Result := Id.run do
  let mut seed := part + 1
  let mut wrong := []
  let mut returned := 0
  for n in List.range 8192 do
    let w := BitVec.ofNat 16 (8 * n + part)
    let code := [w, 0x4770#16, 0x4770#16, 0x0800#16, 0x8001#16]
    let last := n % 2 = 0
    let some img := image code true last | wrong := s!"{w} has no image" :: wrong
    let covers := match Armv6M.decode w with
      | some (.ldrPc _ offset) => (Armv6M.literal code 0 offset).isSome
      | i => i.isSome
    if (img.places[0]?.bind id).isSome != covers then wrong := s!"{w} has a wrong place" :: wrong
    if covers then
      for _ in [:3] do
        let (s, next) := pickState.run seed
        seed := next
        match compare img code true last 0 s with
        | .same => returned := returned + 1
        | .neither => pure ()
        | .different => wrong := s!"{w} is not the same as its image" :: wrong
  return ⟨8192, (if returned < 6000 then [s!"only {returned} runs of single halfwords return"] else []) ++
    wrong.take 10⟩

/-- The word for each line means the line, also at the ends of what fits into it. -/
def words : Result := .all <| instructions.map fun i => check s!"the word for {repr i}" (Line.encodes (some i))
where
  instructions : List RV32.Instr :=
    let few : List RV32.Word := [0, 1, 0x7ff, 0xfffff800, 0xffffffff]
    let even : List RV32.Word := [0, 2, 0x7fe, 0x800, 0xffe, 0xfffff000, 0xfffffffe]
    let far : List RV32.Word := [0, 2, 0x7fe, 0x800, 0xff000, 0xffffe, 0xfff00000, 0xfffffffe]
    let ops : List RV32.Op := [.add, .sub, .sll, .slt, .sltu, .xor, .srl, .sra, .or, .and, .mul, .mulh, .mulhsu,
      .mulhu, .div, .divu, .rem, .remu]
    ops.map (.reg · 1#5 2#5 28#5) ++
    ([.add, .slt, .sltu, .xor, .or, .and] : List RV32.Op).flatMap (fun op => few.map (.imm op 31#5 16#5 ·)) ++
    ([.sll, .srl, .sra] : List RV32.Op).flatMap (fun op => [0, 1, 31].map (.imm op 3#5 5#5 ·)) ++
    [0, 0x1000, 0x7ffff000, 0x80000000, 0xfffff000].map (.lui 9#5 ·) ++
    ([.eq, .ne, .lt, .ge, .ltu, .geu] : List RV32.Branch).flatMap (fun c => even.map (.branch c 6#5 25#5 ·)) ++
    far.map .jump ++
    ([.byte, .half, .word, .byteUnsigned, .halfUnsigned] : List RV32.Load).flatMap
      (fun op => few.map (.load op 7#5 24#5 ·)) ++
    ([.byte, .half, .word] : List RV32.Store).flatMap (fun op => few.map (.store op 7#5 24#5 ·)) ++ [.ret]

/-! ### Made-up code -/

/-- A halfword for place `index` of code with `length` halfwords. -/
def pickHalfword (covered : Array (BitVec 16)) (index length : Nat) : StateM Nat (BitVec 16) := do
  -- branches lead to any halfword, and seldom to one behind the code
  let goal := (← pick (length + 1) : Int) - index - 2
  match ← pick 20 with
  | 0 | 1 | 2 | 3 | 4 | 5 => return 0xd#4 ++ BitVec.ofNat 4 (← pick 14) ++ BitVec.ofInt 8 goal
  | 6 => return 0b11100#5 ++ BitVec.ofInt 11 goal
  | 7 => return 0x4700#16 ||| BitVec.ofNat 16 (← pick 15) <<< 3
  | 8 | 9 => return 0x4770#16
  | 10 => return 0b01001#5 ++ BitVec.ofNat 3 (← pick 8) ++ BitVec.ofNat 8 (← pick 4)
  | 11 => return [0xf000#16, 0xffff#16, 0x4348#16, 0x6800#16][← pick 4]!
  | _ => return covered[← pick covered.size]!

/-- Code that begins at a multiple of four, one of its places and a state. -/
def pickCase (covered : Array (BitVec 16)) : StateM Nat (List (BitVec 16) × Nat × Armv6M.State) := do
  let length := 3 + (← pick 10)
  let code ← (List.range length).mapM (pickHalfword covered · length)
  -- a third of the runs begin inside the code
  let index := (← pick length) * (if (← pick 3) = 0 then 1 else 0)
  return (code ++ [0x4770#16], index, ← pickState)

def cases (count : Nat) : List (List (BitVec 16) × Nat × Armv6M.State) := Id.run do
  let covered := covered
  let mut seed := 1
  let mut all := []
  for _ in [:count] do
    let (one, next) := (pickCase covered).run seed
    seed := next
    all := one :: all
  return all

def show_ (code : List (BitVec 16)) (index : Nat) (s : Armv6M.State) : String :=
  s!"{code.map (·.toHex)} from {index} with {(List.finRange 15).map fun i => (s.regs i).toHex} and {repr s.flags}"

def madeUp (all : List (List (BitVec 16) × Nat × Armv6M.State)) (last : Bool) : Result := Id.run do
  let mut results := []
  let mut returned := 0
  for (code, index, s) in all do
    let some img := image code true last | results := check s!"{code.map (·.toHex)} has an image" false :: results
    let outcome := compare img code true last index s
    if outcome == .same then returned := returned + 1
    results := check (show_ code index s) (outcome != .different) :: results
  return .all <| check s!"{returned} of {all.length} pieces of code return"
    (all.length < 3 * returned && returned < all.length) :: results

/-! ### Mistakes that have to be noticed -/

/-- An image in which every instruction was changed in this way. -/
def changed (change : RV32.Instr → RV32.Instr) (img : Image) : Image :=
  { img with code := img.code.map fun
    | .word w => .word (((RV32.decode w).map fun i => encode (change i)).getD w)
    | other => other }

def mistakes : List (String × (RV32.Instr → RV32.Instr)) := [
  ("`bhi` for C = 1 or Z = 0", fun
    | .reg .and 21#5 21#5 19#5 => .reg .or 21#5 21#5 19#5
    | i => i),
  ("`bgt` that leaves out Z", fun
    | .reg .or 21#5 21#5 22#5 => .reg .or 21#5 22#5 22#5
    | i => i),
  ("`blt` for N = V", fun
    | .branch .lt 21#5 b offset => .branch .ge 21#5 b offset
    | i => i),
  ("`bcs` for C = 0", fun
    | .branch .ge 19#5 b offset => .branch .lt 19#5 b offset
    | i => i),
  ("`bvs` that looks at N", fun
    | .branch c 20#5 b offset => .branch c 17#5 b offset
    | i => i),
  ("jumps that go one line too far", fun
    | .jump offset => .jump (offset + 4#32)
    | i => i),
  ("a return through another register", fun
    | .reg .or 1#5 _ 0#5 => .reg .or 1#5 16#5 0#5
    | i => i),
  ("a return that leaves other bits in a flag's register", fun
    | .reg .and 17#5 a _ => .reg .or 17#5 a 0#5
    | i => i)]

/-- Mistakes that count even where the flags do not count at the end, because code reads them before. -/
def flagMistakes : List (String × (RV32.Instr → RV32.Instr)) :=
  [Flag.n, .z, .c, .v].map fun f => (s!"{repr f} is not calculated", fun
    | .reg op rd a b => .reg op (if rd = Sat.Arm.flagPlace f then 0#5 else rd) a b
    | .imm op rd a value => .imm op (if rd = Sat.Arm.flagPlace f then 0#5 else rd) a value
    | i => i)

def noticed (all : List (List (BitVec 16) × Nat × Armv6M.State)) (label : String)
    (change : RV32.Instr → RV32.Instr) (last : Bool) : Result :=
  let found := all.countP fun (code, index, s) => match image code true last with
    | some img => compare (changed change img) code true last index s == .different
    | none => false
  check s!"{label}: noticed by {found} pieces of code" (0 < found)

/-! ### The examples -/

def examples : IO Result := do
  let mut results := []
  let mut count := 0
  for entry in ← System.FilePath.readDir "examples" do
    let file := entry.path / "claim.json"
    unless ← file.pathExists do continue
    match ← (ClaimFile.load file).toBaseIO with
    | .ok (.plain { claim := .armv6m c, .. }) =>
      count := count + 1
      for (side, code) in [("left", c.left), ("right", c.right)] do
        let mut seed := 1
        let mut returned := 0
        let mut wrong := 0
        let some img := image code c.align c.compareFlags | results := check s!"{file}, {side}, has an image" false :: results
        for _ in [:50] do
          let (s, next) := pickState.run seed
          seed := next
          match compare img code c.align c.compareFlags 0 s with
          | .same => returned := returned + 1
          | .neither => pure ()
          | .different => wrong := wrong + 1
        results := check s!"{file}, {side}: {returned} of 50 runs return, {wrong} are wrong"
          (wrong == 0 && 30 ≤ returned) :: results
    | _ => pure ()
  return .all (check s!"{count} Arm examples" (25 ≤ count) :: results)

/-- What a branch to no instruction, a load behind the code and a load in code that is not aligned do. -/
def outside : Result := .all <| [
  ("a branch behind the code", [0xe002#16, 0x4770#16], true, 0),
  ("a branch before the code", [0x4770#16, 0xe7f0#16], true, 1),
  ("a branch into an instruction of 32 bits", [0xe001#16, 0x4770#16, 0xf000#16, 0x4770#16], true, 0),
  ("the end of the code", [0x2001#16], true, 0),
  ("a load behind the code", [0x4801#16, 0x4770#16], true, 0),
  ("a load in code that is not aligned", [0x4800#16, 0x4770#16, 0x1234#16, 0x5678#16], false, 0)].map
    fun (label, code, aligned, index) => check label <| match image code aligned true with
      | some img => compare img code aligned true index ⟨fun _ => 1#32, flags 0⟩ == .neither
      | none => false

def suite : Suite where
  name := "images of Arm code"
  run _ := do
    let all := cases 1000
    let one (f : Unit → Result) : IO Result := IO.lazyPure f
    Samples.sideBySide <|
      [examples, one fun _ => .all [words, outside], one fun _ => madeUp all true, one fun _ => madeUp all false] ++
      (List.range 8).map (fun part => one fun _ => halfwords part) ++
      mistakes.map (fun (label, change) => one fun _ => noticed all label change true) ++
      flagMistakes.map fun (label, change) => one fun _ => noticed all label change false

end Tests.ArmImage
