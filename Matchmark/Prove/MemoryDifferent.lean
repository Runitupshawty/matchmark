/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Fast

/-!
# Inputs with memory

Looks for a difference between two pieces of code that use memory. An input says what the registers hold, and what
the bytes hold that the code loads from or stores to. A few first runs tell which bytes these are. The parts of
memory are far from each other in these runs. Later ones also move a register, so that a load or store of one
part falls on one of another part.
-/

set_option autoImplicit false

namespace Matchmark.Prove.MemoryDifferent

open RV32
open Fast (Values Side get)
open Search (Outcome Reached Trials)

/-- So many bytes of memory, from this register's first value plus a constant on. -/
private structure Cell where
  reg : Reg
  offset : Word
  size : Nat
  deriving DecidableEq, Hashable, Inhabited

/--
A claim, prepared for trying many inputs. The values of an input are the 32 registers, then what each cell holds,
and last a number that says what all other bytes hold.
-/
private structure Question where
  claim : Claim
  left : Side
  right : Side
  /-- the compared registers that either side writes; the others cannot differ -/
  watched : List Reg
  /-- the registers from which parts of memory count, without those that have to equal a number -/
  bases : List Reg
  /-- the other registers whose first values can matter -/
  numbers : List Reg
  cells : Array Cell := #[]

private def Question.of (c : Claim) : Question :=
  let left := Side.of c.left
  let right := Side.of c.right
  let fixed := 0#5 :: c.assume.filterMap fun
    | .eq reg _ => some reg
    | .below .. | .multipleOf .. | .signed .. | .apart .. => none
  let bases := (c.memory.map (·.reg)).eraseDups.filter (· ∉ fixed)
  let watched := Fast.watched c left right
  -- one way through the code may write a register that another way leaves as it was
  let numbers := (left.reachable ++ right.reachable).flatMap Fast.reads ++ 1#5 :: watched
  { claim := c, left, right, watched, bases, numbers := numbers.eraseDups.filter (· ∉ fixed ++ bases) }

private def regs (values : Values) : Regs := fun reg => get values reg

/-- The place behind the cells. -/
private def Question.rest (q : Question) : Nat := 32 + q.cells.size

/--
What the four bytes at an address hold if they are in no cell: zeros for 0, a one in each byte for 1, and
otherwise a number that depends on the address.
-/
private def filler (seed address : Word) : Word :=
  if seed.toNat < 2 then seed * 0x01010101#32
  else
    let x := (address + seed) * 0x9e3779b1#32
    let x := (x ^^^ (x >>> 15)) * 0x85ebca77#32
    x ^^^ (x >>> 13)

/--
Memory when the code is entered. If two cells have a byte in common, the last one says what it holds. The code can use a
cell only at a multiple of its size, so it does not matter what comes of any other one. The bytes that the claim gives
numbers for hold them, whatever the cells say.
-/
private def Question.memory (q : Question) (values : Values) : Fast.Memory := Id.run do
  let seed := values.getD q.rest 0#32
  let mut memory : Fast.Memory := { first := filler seed }
  for index in [:q.cells.size] do
    let cell := q.cells[index]!
    memory := memory.store (get values cell.reg + cell.offset) (values.getD (32 + index) 0#32) cell.size
  for (address, byte) in knownBytes q.claim (regs values) do
    memory := memory.store address (byte.setWidth 32) 1
  let filled := memory
  return { parts := q.claim.parts (regs values), first := filled.word }

/-- The addresses of the bytes that have to be the same at the end and are not. -/
private def Question.differing (q : Question) (values : Values) (a b : Fast.Memory) : List Word :=
  let words := a.changed.keys ++ b.changed.keys.filter (!a.changed.contains ·)
  words.flatMap fun word =>
    let x := a.word word ^^^ b.word word
    if x = 0#32 then [] else (List.range 4).filterMap fun k =>
      let address := word + .ofNat 32 k
      if (x >>> (8 * k)) &&& 0xff#32 ≠ 0#32 && !decide (q.claim.mayDifferAt (regs values) address) then some address
      else none

/-- Whether the bytes that the claim gives numbers for hold them. Not so if two of them are at one address. -/
private def Question.knownHold (q : Question) (values : Values) (memory : Fast.Memory) : Bool :=
  (knownBytes q.claim (regs values)).all fun (address, byte) => memory.load address 1 = byte.setWidth 32

/-- What the two sides do with these values. -/
private def Question.trace (q : Question) (limit : Nat) (values : Values) (reached : Reached) :
    Outcome × Reached :=
  if !decide (q.claim.Meets (regs values)) then (.nothing, reached)
  else
    let memory := q.memory values
    let (first, second) := reached
    if !q.knownHold values memory then (.nothing, (first, second)) else
    match q.left.trace limit values memory first with
    | (.late _, first) => (.late, (first, second))
    | (.outside _, first) => (.outside, (first, second))
    | (.returned a after m, first) =>
      match q.right.trace limit values memory second with
      | (.late _, second) => (.late, (first, second))
      | (.outside _, second) => (.outside, (first, second))
      | (.returned b after' n, second) =>
        let x := get a 1#5
        let y := get b 1#5
        (if (x ^^^ y) &&& 0xfffffffe#32 = 0#32 && q.watched.all (fun reg => get a reg = get b reg) &&
            (q.differing values after after').isEmpty then .same m n
        else if (x ||| y) &&& 2#32 = 0#32 then .difference
        else .nothing, (first, second))

private def Question.outcome (q : Question) (limit : Nat) (values : Values) : Outcome :=
  (q.trace limit values (#[], #[])).1

/-- All loads and stores of both sides with these values. -/
private def Question.accesses (q : Question) (limit : Nat) (values : Values) : Array Fast.Access :=
  let memory := q.memory values
  let of : Fast.End → Array Fast.Access
    | .returned _ after _ | .late after | .outside after => after.accesses
  of (q.left.run limit values memory) ++ of (q.right.run limit values memory)

/--
The cells for these loads and stores, at most so many. If parts of memory at several registers have the bytes, each of
them gets a cell. So a part that moves takes along what it holds.
-/
private def Question.cellsFor (q : Question) (values : Values) (most : Nat) (known : Array Cell)
    (accesses : Array Fast.Access) : Array Cell := Id.run do
  let parts := q.claim.memory.map fun part => (part.reg, part.region (regs values))
  let mut cells := known
  let mut seen := Std.HashSet.ofArray known
  for access in accesses do
    for (reg, region) in parts do
      let cell := ⟨reg, access.address - get values reg, access.size⟩
      if cells.size < most && region.Has access.address access.size && !seen.contains cell then
        seen := seen.insert cell
        cells := cells.push cell
  return cells

/-- The same input with other cells. Bytes that were in a cell and are in none any more count with the rest. -/
private def Question.withCells (q : Question) (cells : Array Cell) (values : Values) : Question × Values :=
  let memory := q.memory values
  let contents : Array Word := cells.map fun cell =>
    (List.range cell.size).foldr (init := 0#32) fun (i : Nat) (value : Word) =>
      (value <<< 8) ||| memory.load (get values cell.reg + cell.offset + .ofNat 32 i) 1
  ({ q with cells }, values.extract 0 32 ++ contents ++ #[values.getD q.rest 0#32])

/-- The input for these values, with the bytes that either side loads or stores. -/
private def Question.input (q : Question) (values : Values) : Input :=
  let memory := q.memory values
  let used := (q.accesses searchStepLimit values).toList.filter fun access =>
    memory.load access.address access.size ≠ 0#32
  ({ registers := Fast.registersOf (values.extract 0 32)
     bytes := sortedBytes <| used.flatMap fun access => (List.range access.size).map fun i =>
      let address := access.address + .ofNat 32 i
      (address, (memory.load address 1).setWidth 8) } : Input).withKnown q.claim

/-- The values for an input. Every byte that it names is a cell. -/
private def Question.withInput (q : Question) (input : Input) : Question × Values :=
  ({ q with cells := (input.bytes.map fun (address, _) => ⟨0#5, address, 1⟩).toArray },
    Fast.valuesOf input ++ (input.bytes.map fun (_, byte) => byte.setWidth 32).toArray ++ #[0#32])

/--
How both sides end with this input, if they do within the limit: after how many steps at most, and a byte that differs,
if there is one.
-/
def ends (c : Claim) (input : Input) (limit : Nat) : Option (Nat × Option Word) := do
  let (q, values) := (Question.of c).withInput input
  let memory := q.memory values
  let .returned _ after m := q.left.run limit values memory | none
  let .returned _ after' n := q.right.run limit values memory | none
  return (max m n, (q.differing values after after').head?)

/--
The same values with the parts of memory far from each other and from address zero, each register on a multiple of
sixteen. Nothing changes if the conditions rule that out.
-/
private def Question.apart (q : Question) (start : Values) : Values := Id.run do
  let c := q.claim
  let taken := (c.memory.filter (·.reg ∉ q.bases)).map fun part =>
    let first := (part.region (regs start)).base.toNat
    (first, first + part.size)
  let mut values := start
  let mut next := 0x1000
  for reg in q.bases do
    let parts := c.memory.filter (·.reg = reg)
    let before := (parts.map fun part => (-part.offset.toInt).toNat).foldl max 0
    let behind := (parts.map fun part => (part.offset.toInt + part.size).toNat).foldl max 0
    -- parts that are as large as all of memory cannot be apart from anything
    let behind := min behind 0x100000
    let unit := (multipleOf c.assume reg).lcm 16
    let up (n unit : Nat) := (n + unit - 1) / unit * unit
    for _ in [:taken.length + 1] do
      let value := up (next + before) unit
      if let some (_, last) := taken.find? fun (first, last) => first < value + behind && value - before < last then
        next := up last 0x1000
    let value := up (next + before) unit
    values := values.set! reg.toNat (.ofNat 32 value)
    next := up (value + behind) 0x1000
  return if decide (c.Meets (regs values)) then values else start

/--
The input with its parts of memory far from each other, if the conditions allow that. Bytes do not move, except
those that the claim gives numbers for.
-/
def apart (c : Claim) (input : Input) : Input :=
  input.withRegisters c (Fast.registersOf ((Question.of c).apart (Fast.valuesOf input)))

/-- An input that counts, if the search finds one. The bytes that the claim gives numbers for must not clash in it. -/
def allowed (c : Claim) : Option Input := do
  let start := (← (Input.meeting c.assume).toOption).withKnown c
  [start, apart c start].find? (decide <| c.Allows ·.state)

/-- A number that meets the conditions about this register alone. That is this one if it meets them. -/
def fit (c : Claim) (reg : Reg) (value : Word) : Word :=
  fitted c.assume reg value

/--
1, or the least number behind it that the conditions about this register allow, if it has to be a multiple of a number.
A loop that goes round so many times stands still at 0, and no run comes to the loads and stores in it.
-/
def least (c : Claim) (reg : Reg) : Word :=
  let one := fit c reg 1#32
  if one = 0#32 then fit c reg (.ofNat 32 (multipleOf c.assume reg)) else one

/-- The most cells that the search knows by name. -/
private def mostCells : Nat := 64

/--
Inputs with which the search begins, and the question with the cells that they use. The parts of memory are far from
each other, the other registers hold 1 or the least number that they may hold instead, and the simplest contents of
memory come first.
-/
private def Question.starts (q : Question) (start : Values) : Question × Array Values :=
  let numbered := (q.numbers.filter (· ≠ 1#5)).foldl (init := q.apart start) fun values reg =>
    values.set! reg.toNat (least q.claim reg)
  let starts := #[0#32, 1#32, 2#32].map numbered.push
  let cells := starts.foldl (init := #[]) fun cells values =>
    q.cellsFor values mostCells cells (q.accesses quickSteps values)
  ({ q with cells }, starts.map fun values => (q.withCells cells values).2)

/-- For each place, the values worth trying in it, the best ones first. -/
private def Question.candidates (q : Question) (start : Values) : Array (Array Word) := Id.run do
  let c := q.claim
  let numbers := Fast.numbers c q.left q.right start (q.memory start)
  -- a compiler can turn a comparison with a number into the addition of the negated number
  let numbers := (numbers ++ numbers.map (0#32 - ·)).eraseDups
  -- where parts begin and end, and where the code loads and stores
  let spots (reg : Reg) : List Word :=
    ((q.cells.toList.filter (·.reg = reg)).map (·.offset) ++
      (c.memory.filter (·.reg = reg)).flatMap fun part => [part.offset, part.offset + .ofNat 32 part.size]).eraseDups
  let everywhere := (c.memory.map (·.reg)).eraseDups
  let addresses := everywhere.flatMap fun reg => (spots reg).map (get start reg + ·)
  let mut all : Array (Array Word) := .replicate (q.rest + 1) #[]
  for reg in q.bases do
    -- a spot at this register on one at another register, those near the beginnings first
    let own := (spots reg).zipIdx
    let others := (everywhere.filter (· ≠ reg)).flatMap fun other => ((spots other).map (get start other + ·)).zipIdx
    let pairs := (own.flatMap fun (offset, i) => others.map fun (address, j) => (i + j, address - offset)).mergeSort
      fun a b => a.1 ≤ b.1
    all := all.set! reg.toNat (((pairs.take 1000).map (·.2) ++ numbers).map (fit c reg)).eraseDups.toArray
  for reg in q.numbers do
    all := all.set! reg.toNat ((numbers ++ addresses).map (fit c reg)).eraseDups.toArray
  let contents (size : Nat) : Array Word :=
    let bits := if size = 4 then 0xffffffff#32 else (1#32 <<< (8 * size)) - 1#32
    ((numbers ++ addresses).map (· &&& bits)).eraseDups.toArray
  let ones := contents 1
  let twos := contents 2
  let fours := contents 4
  for (cell, k) in q.cells.zipIdx do
    all := all.set! (32 + k) (if cell.size = 1 then ones else if cell.size = 2 then twos else fours)
  return all.set! q.rest #[0#32, 1#32, 2#32, 3#32]

/--
Goes through inputs until `shows` holds for one or the time is up: the starts, then those with another value in
one place, then those with other values in a few places.
-/
private def Question.walk (q : Question) (starts : Array Values) (deadline : Nat) (shows : Values → IO Bool) :
    IO (Option Values) := do
  for values in starts do
    if ← shows values then return some values
  let some first := starts[0]? | return none
  let candidates := q.candidates first
  let places := (q.bases ++ q.numbers).toArray.map (·.toNat) ++ (Array.range (q.cells.size + 1)).map (32 + ·)
  let began ← IO.monoMsNow
  let half := began + (deadline - began) / 2
  let most := candidates.foldl (fun most values => max most values.size) 0
  let mut time := began
  for k in [:most] do
    if half < time then break
    for values in starts do
      time ← IO.monoMsNow
      if half < time then break
      for place in places do
        if let some value := candidates[place]![k]? then
          let values := values.set! place value
          if ← shows values then return some values
  let mut seed : UInt64 := 0x123456789abcdef
  let next (seed : UInt64) : UInt64 :=
    let seed := seed ^^^ (seed <<< 13)
    let seed := seed ^^^ (seed >>> 7)
    seed ^^^ (seed <<< 17)
  while (← IO.monoMsNow) < deadline do
    -- one look at the clock for several inputs
    for _ in [:32] do
      seed := next seed
      let mut values := starts[(seed >>> 8).toNat % starts.size]!
      for _ in [:1 + (seed >>> 40).toNat % 4] do
        seed := next seed
        let place := places[(seed >>> 8).toNat % places.size]!
        let number := (seed >>> 32).toNat
        let known := candidates[place]!
        values := values.set! place <|
          if (seed >>> 4) &&& 1 = 0 && !known.isEmpty then known[number % known.size]!
          else .ofNat 32 (number % 2 ^ ((seed >>> 16).toNat % 33))
      if ← shows values then return some values
  return none

/-- An input that is made simpler step by step, and how many more changes may be tried. -/
private abbrev Simplifying := StateM (Values × Nat)

/-- Keeps a change if the input still shows a difference. -/
private def Question.keep (q : Question) (limit : Nat) (change : Values → Values) : Simplifying Bool := do
  let (values, left) ← get
  if left = 0 then return false
  let changed := change values
  let kept := q.outcome limit changed matches .difference
  set (if kept then changed else values, left - 1)
  return kept

/-- Makes the number in one place smaller: 0, 1 or 2, or it loses bits at the top and then at the bottom. -/
private def Question.reduce (q : Question) (limit place : Nat) : Simplifying Unit := do
  let first (numbers : Word → List Word) : Simplifying Bool := do
    let value := (← get).1.getD place 0#32
    for smaller in ((numbers value).filter (·.toNat < value.toNat)).eraseDups do
      if ← q.keep limit (·.set! place smaller) then return true
    return false
  let most := (List.range 32).reverse
  unless ← first fun _ => [0#32, 1#32, 2#32] do
    discard <| first fun value => most.map fun n => value <<< n >>> n
    discard <| first fun value => most.map fun n => value >>> n <<< n

/-- Sets as many cells to zero as possible, first many of them together. -/
private def Question.clear (q : Question) (limit : Nat) : Simplifying Unit := do
  let mut size := q.cells.size
  while 0 < size do
    for k in [:(q.cells.size + size - 1) / size] do
      let places := (List.range size).map (32 + k * size + ·) |>.filter (· < q.rest)
      let (now, _) ← get
      if places.any fun place => now.getD place 0#32 ≠ 0#32 then
        discard <| q.keep limit fun values => places.foldl (·.set! · 0#32) values
    size := size / 2

/-- The steps that both sides take together at most, with room for a change that makes them take a few more. -/
private def Question.limit (q : Question) (values : Values) : Nat :=
  match q.outcome searchStepLimit values, q.left.run searchStepLimit values (q.memory values),
      q.right.run searchStepLimit values (q.memory values) with
  | .difference, .returned _ _ m, .returned _ _ n => max quickSteps (max m n)
  | _, _, _ => quickSteps

/-- The same input, with a cell for each load and store and zero in all other bytes. -/
private def Question.explicit (q : Question) (values : Values) : Question × Values :=
  let cells := q.cellsFor values searchStepLimit #[] (q.accesses searchStepLimit values)
  let (q, values) := q.withCells cells values
  (q, values.set! q.rest 0#32)

/-- Smaller numbers in registers, the parts of memory in these places, and less in memory. -/
private def Question.simpler (q : Question) (limit : Nat) (placed : Values) : Simplifying Unit := do
  for reg in q.numbers do q.reduce limit reg.toNat
  unless ← q.keep limit fun values =>
      q.bases.foldl (fun values reg => values.set! reg.toNat (get placed reg)) values do
    -- the parts have to stay where they are for each other, but not where they are in memory
    discard <| q.keep limit fun values =>
      let lowest := (q.bases.map fun reg => (get values reg).toNat).foldl min (2 ^ 32)
      let shift := 0x1000#32 - (.ofNat 32 lowest &&& 0xfffffff0#32)
      q.bases.foldl (fun values reg => values.set! reg.toNat (get values reg + shift)) values
  q.clear limit
  for k in [:q.cells.size] do q.reduce limit (32 + k)

/--
An input that shows a difference, made as simple as possible. Fewer rounds of a loop use fewer cells, and with less in
memory more changes can show the difference. So a second round changes what the first one leaves.
-/
private def Question.simplify (q : Question) (placed values : Values) : Input := Id.run do
  let mut (q, values, left) := (q, values, 2000)
  for _ in [:2] do
    (q, values) := q.explicit values
    (values, left) := ((q.simpler (q.limit values) placed).run (values, left)).2
  return q.input values

/--
An input that shows a difference and is easier to read than this one, or the same one. `none` if this one does
not show a difference, not even with a return address that is a multiple of four.
-/
def simplify (c : Claim) (input : Input) : Option Input := do
  let q := Question.of c
  let placed := q.apart (Fast.valuesOf (← (Input.meeting c.assume).toOption))
  let (known, given) := q.withInput input
  let values ← [given, given.set! 1 (get given 1#5 &&& 0xfffffffc#32)].find? fun values =>
    known.outcome searchStepLimit values matches .difference
  return known.simplify placed values

/-- Tries inputs for about this long, or until one shows a difference. The first one has to meet the conditions. -/
def find (c : Claim) (start : Input) (milliseconds : Nat) : IO (Trials Input) := do
  let deadline := (← IO.monoMsNow) + milliseconds
  let q := Question.of c
  let start := Fast.valuesOf start
  let (q, starts) := q.starts start
  let t ← Search.trials (q.walk starts deadline) (q.trace searchStepLimit)
    (.replicate c.left.length false, .replicate c.right.length false)
  let t := { t with reached := (q.left.reached t.reached.1, q.right.reached t.reached.2) }
  return { t.map q.input with input := t.input.map (q.simplify (q.apart start)) }

end Matchmark.Prove.MemoryDifferent
