/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Std.Data.HashMap
import Matchmark.Prove.Input
import Matchmark.Prove.Search

/-!
# Fast runs

The search for a difference tries many inputs. These runs do the same as the model, with arrays and tables in
place of functions. Nothing is proved about them: the model runs an input again before a proof uses it.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Fast

open RV32

/-- All registers. There can be more behind them, which the code does not reach. -/
abbrev Values := Array Word

def get (values : Values) (i : Reg) : Word :=
  if i = 0#5 then 0#32 else values[i.toNat]!

/-- Does the same as `exec` in the model. -/
def step (values : Values) : Instr → Values
  | .reg op rd rs1 rs2 => values.set! rd.toNat (op.eval (get values rs1) (get values rs2))
  | .imm op rd rs1 value => values.set! rd.toNat (op.eval (get values rs1) value)
  | .lui rd value => values.set! rd.toNat value
  | .branch .. | .jump .. | .load .. | .store .. | .ret => values

/-- A load or store in a run. -/
structure Access where
  address : Word
  size : Nat
  store : Bool

/--
Memory in a run, as words at multiples of four. All bytes of a load or store that the model allows are in one of
them.
-/
structure Memory where
  /-- the parts that the code may use -/
  parts : List Region := []
  /-- the word at a multiple of four when the run starts -/
  first : Word → Word := fun _ => 0#32
  /-- the words that the code stored to -/
  changed : Std.HashMap Word Word := {}
  accesses : Array Access := #[]

/-- The word at this multiple of four. -/
def Memory.word (m : Memory) (address : Word) : Word :=
  match m.changed[address]? with
  | some word => word
  | none => m.first address

/-- The number in so many bytes from this address on, which are all in one word. -/
def Memory.load (m : Memory) (address : Word) (size : Nat) : Word :=
  let word := m.word (address &&& 0xfffffffc#32) >>> (8 * (address.toNat % 4))
  if size = 4 then word else word &&& ((1#32 <<< (8 * size)) - 1#32)

/-- Memory after storing the lowest bytes of a number, so many that they are all in one word. -/
def Memory.store (m : Memory) (address value : Word) (size : Nat) : Memory :=
  let shift := 8 * (address.toNat % 4)
  let bits := (if size = 4 then 0xffffffff#32 else (1#32 <<< (8 * size)) - 1#32) <<< shift
  let place := address &&& 0xfffffffc#32
  let word := (m.word place &&& ~~~bits) ||| ((value <<< shift) &&& bits)
  { m with changed := m.changed.insert place word }

/-- The register an instruction writes. Writing `x0` does nothing. -/
def written : Instr → Reg
  | .reg _ rd .. | .imm _ rd .. | .lui rd _ | .load _ rd .. => rd
  | .branch .. | .jump .. | .store .. | .ret => 0#5

/-- What a word of the code does. Decoded once, with the index that a branch or a jump leads to. -/
inductive Prepared where
  | ordinary (i : Instr)
  | branch (condition : Branch) (a b : Reg) (target : Option Nat)
  | jump (target : Option Nat)
  | load (op : Load) (rd base : Reg) (offset : Word)
  | store (op : Store) (base value : Reg) (offset : Word)
  | ret
  | unsupported

private def prepare (code : List Encoded) : Array Prepared :=
  (code.zipIdx.map fun (word, index) => (show Prepared from
    match word.decode with
    | none => .unsupported
    | some (.branch c a b offset) => .branch c a b (RV32.target code index offset)
    | some (.jump offset) => .jump (RV32.target code index offset)
    | some (.load op rd base offset) => .load op rd base offset
    | some (.store op base value offset) => .store op base value offset
    | some .ret => .ret
    | some i => .ordinary i)).toArray

/-- How a run ends. -/
inductive End where
  /-- at a `ret`, with these registers, with this memory and after so many steps -/
  | returned (values : Values) (memory : Memory) (steps : Nat)
  /-- not within the limit on steps, or at a place from which the code never returns -/
  | late (memory : Memory)
  /-- at a load or store that the model does not allow. Memory is as it was before. -/
  | outside (memory : Memory)

/--
Runs code, and calls `note` with each number that it writes to a register. In `seen` it marks the places of
the instructions that it gets to, as far as the array goes.
-/
@[specialize] private def runWith {α : Type} (note : α → Word → α) (start : α) (code : Array Prepared) (limit : Nat)
    (input : Values) (memory : Memory) (seen : Array Bool) : End × α × Array Bool := Id.run do
  let mut seen := seen
  let mut values := input
  let mut memory := memory
  let mut index : Nat := 0
  let mut noted := start
  for count in [:limit] do
    seen := seen.setIfInBounds index true
    match code[index]? with
    | none | some .unsupported => return (.late memory, noted, seen)
    | some .ret => return (.returned values memory (count + 1), noted, seen)
    | some (.ordinary i) =>
      values := step values i
      noted := note noted (get values (written i))
      index := index + 1
    | some (.branch condition a b target) =>
      if condition.eval (get values a) (get values b) then
        match target with
        | some next => index := next
        | none => return (.late memory, noted, seen)
      else index := index + 1
    | some (.jump target) =>
      match target with
      | some next => index := next
      | none => return (.late memory, noted, seen)
    | some (.load op rd base offset) =>
      let address := get values base + offset
      unless allowed memory.parts address op.size false do return (.outside memory, noted, seen)
      let value := op.extend (memory.load address op.size)
      values := values.set! rd.toNat value
      noted := note noted value
      memory := { memory with accesses := memory.accesses.push ⟨address, op.size, false⟩ }
      index := index + 1
    | some (.store op base value offset) =>
      let address := get values base + offset
      unless allowed memory.parts address op.size true do return (.outside memory, noted, seen)
      memory := memory.store address (get values value) op.size
      memory := { memory with accesses := memory.accesses.push ⟨address, op.size, true⟩ }
      index := index + 1
  return (.late memory, noted, seen)

private def runPrepared (code : Array Prepared) (limit : Nat) (input : Values) (memory : Memory)
    (seen : Array Bool) : End × Array Bool :=
  let (ended, _, seen) := runWith (fun _ _ => ()) () code limit input memory seen
  (ended, seen)

def reads : Instr → List Reg
  | .reg _ _ rs1 rs2 => [rs1, rs2]
  | .imm _ _ rs1 _ => [rs1]
  | .branch _ a b _ => [a, b]
  | .load _ _ base _ => [base]
  | .store _ base value _ => [base, value]
  | .lui .. | .jump .. | .ret => []

/-- The instructions that some way through the code gets to, without jumps and `ret`. -/
private def reachableInstructions (code : Array Prepared) : List Instr := Id.run do
  let mut pending := [0]
  let mut seen := Array.replicate code.size false
  let mut found : List Instr := []
  while !pending.isEmpty do
    let index := pending.head!
    pending := pending.tail!
    if seen[index]? == some false then
      seen := seen.set! index true
      let plain : Option Instr := match code[index]? with
        | some (.ordinary i) => some i
        | some (.load op rd base offset) => some (.load op rd base offset)
        | some (.store op base value offset) => some (.store op base value offset)
        | _ => none
      match code[index]?, plain with
      | _, some i =>
        found := i :: found
        pending := (index + 1) :: pending
      | some (.branch c a b target), _ =>
        found := .branch c a b 0#32 :: found
        pending := (index + 1) :: (target.toList ++ pending)
      | some (.jump target), _ => pending := target.toList ++ pending
      | _, _ => pure ()
  return found

/-- One side of a claim, prepared for many runs. -/
structure Side where
  /-- what runs before the `ret`, if there are no branches, jumps, loads and stores on the way -/
  straight : Option (List Instr)
  code : Array Prepared
  reachable : List Instr

def Side.of (code : List Encoded) : Side :=
  let prepared := prepare code
  { straight := instructions code, code := prepared, reachable := reachableInstructions prepared }

/-- Runs one side. The limit is only for code with branches, jumps, loads and stores. -/
def Side.run (side : Side) (limit : Nat) (input : Values) (memory : Memory := {}) : End :=
  match side.straight with
  | some code => .returned (code.foldl step input) memory (code.length + 1)
  | none => (runPrepared side.code limit input memory #[]).1

/--
The same, and marks in `seen` what the run gets to. Code without branches, jumps, loads and stores is run as a
whole, so only the first place is marked, and `Side.reached` adds the others.
-/
def Side.trace (side : Side) (limit : Nat) (input : Values) (memory : Memory) (seen : Array Bool) :
    End × Array Bool :=
  match side.straight with
  | some code => (.returned (code.foldl step input) memory (code.length + 1), seen.setIfInBounds 0 true)
  | none => runPrepared side.code limit input memory seen

/-- What runs got to, from what `Side.trace` marked. -/
def Side.reached (side : Side) (seen : Array Bool) : Array Bool :=
  match side.straight with
  | some code => if seen[0]? = some true then seen.mapIdx fun i _ => decide (i ≤ code.length) else seen
  | none => seen

/-- The compared registers that either side writes. The others cannot differ. -/
def watched (c : Claim) (left right : Side) : List Reg :=
  ((left.reachable ++ right.reachable).map written).eraseDups.filter fun reg => reg ≠ 0#5 && reg ∉ c.mayDiffer

/--
The limit on steps with which the search begins if there are branches or jumps. Few runs take longer,
and those that never end would use up the time.
-/
def _root_.Matchmark.Prove.quickSteps : Nat := 256

/--
Values worth trying: round numbers, and the numbers in the code, in what it computes in its first steps
from here and in the conditions, each with its neighbours.
-/
def numbers (c : Claim) (left right : Side) (start : Values) (memory : Memory := {}) : List Word :=
  let powers := (List.range 32).map (1#32 <<< ·)
  let constants := (left.reachable ++ right.reachable).filterMap fun
    | .imm _ _ _ value | .lui _ value => some value
    | _ => none
  let limits := c.assume.filterMap fun
    | .eq _ value | .below _ value => some value
    | .signed _ bits => some (1#32 <<< (bits - 1))
    | _ => none
  let computed (side : Side) :=
    (runWith (fun seen value => value :: seen) [] side.code quickSteps start memory #[]).2.1
  ([0#32, 0xaaaaaaaa#32, 0x55555555#32] ++ powers ++ constants ++ limits ++
    computed left ++ computed right).flatMap (fun v => [v, v + 1, v - 1]) |>.eraseDups

/-- The registers for an input. -/
def valuesOf (input : Input) : Values :=
  input.registers.foldl (fun values (reg, value) => values.set! reg.toNat value) (.replicate 32 0#32)

/-- The registers that do not hold zero. -/
def registersOf (values : Values) : List (Reg × Word) :=
  (List.range 32).filterMap fun i =>
    let reg := BitVec.ofNat 5 i
    if get values reg = 0#32 then none else some (reg, get values reg)

end Matchmark.Prove.Fast
