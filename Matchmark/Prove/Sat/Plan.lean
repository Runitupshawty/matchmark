/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Std.Data.HashMap
import Matchmark.Prove.Input
import Matchmark.Prove.Sat.Check
import Matchmark.Show

/-!
# How far to follow a loop, and which cells of memory to use

`problem` needs a plan for each side: after how many steps to give up the first place that is still on its
way. Here some test runs decide that. They go along with the places, and a loop is followed as long as one of
them is in it.

Another input may need more rounds. Then the clauses do not contradict each other, and the solver names such
an input. With that one as another test run, the plan gets longer.

`problem` also needs the cells of memory. A load or store that comes to an address without a cell adds one, if
the claim allows it. From then on every open place has one more row, and so does the start of the other side.
Four bytes that are only used together are one cell. If some load or store uses one of them without the others,
each is a cell of its own. That can turn out late, and then the search for the cells begins again.

Nothing here is trusted, and nothing is proved about it: with a bad plan there is just no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- What `problem` needs besides the claim. -/
structure Plans where
  cells : List Cell
  left : List Nat
  right : List Nat
  deriving DecidableEq, Repr

/-- A test run on its way: the next instruction, what registers and memory hold, and the steps so far. -/
private structure Run where
  input : Input
  index : Nat
  values : Array Word
  mem : Mem
  steps : Nat

private def Run.start (input : Input) : Run :=
  -- of two bytes at one address the last one stays in the table, and the first one counts
  let bytes : Std.HashMap Word (BitVec 8) := .ofList input.bytes.reverse
  { input, index := 0, values := .ofFn fun i : Fin 32 => input.regs (.ofFin i), mem := (bytes.getD · 0#8), steps := 0 }

/-- One instruction further. A run that has returned is behind the last instruction, like a place. -/
private def Run.next (c : Claim) (code : List Encoded) (run : Run) : Option Run :=
  let at' (index : Nat) (r : Regs) (mem : Mem) : Run :=
    { run with index, values := .ofFn fun i : Fin 32 => r (.ofFin i), mem, steps := run.steps + 1 }
  match RV32.step code (c.parts run.input.regs) run.index ⟨fun i => run.values.getD i.toNat 0#32, run.mem⟩ with
  | none => none
  | some (.at index s) => some (at' index s.regs s.mem)
  | some (.exit e) => some (at' code.length e.regs e.mem)

/-- The instructions to which a branch or a jump goes back. Every loop has one. -/
private def heads (code : List Encoded) : List Nat :=
  List.eraseDups <| code.zipIdx.filterMap fun (word, index) =>
    match word.decode with
    | some (.branch _ _ _ offset) | some (.jump offset) =>
      (target code index offset).filter (· ≤ index)
    | _ => none

/-- The address of a cell, for people. -/
def Cell.text (cell : Cell) : String :=
  if cell.reg = 0#5 then s!"0x{cell.offset.toHex}"
  else
    let offset := cell.offset.toInt
    ClaimFile.regName cell.reg ++
      if offset = 0 then "" else if offset < 0 then s!" - {-offset}" else s!" + {offset}"

/-- One side on its way, and the cells that were found up to there. -/
private structure Walk where
  s : Paths
  /-- the rows at the start -/
  row : Rows
  /-- the cells in the order of their numbers -/
  cells : List Cell
  layout : Layout
  /-- the bytes that have to be cells of their own, each by the number of its register and the constant -/
  single : List (Nat × Word)
  /-- One of these bytes is also in a cell of four bytes, so the search for the cells has to begin again. -/
  again : Bool := false

/-- The address of the load or store that comes next, the number of its bytes, and whether it is a store. -/
private def Walk.access (w : Walk) (at' : Index (Encoded × Nat)) : Option (Nat × Word × Nat × Bool) := do
  let p ← w.s.places.head?
  match (at'.find p.index).bind Encoded.decode with
  | some (.load op _ rs1 offset) =>
    let (base, plus) := w.s.address p rs1 offset
    some (base, plus, op.size, false)
  | some (.store op rs1 _ offset) =>
    let (base, plus) := w.s.address p rs1 offset
    some (base, plus, op.size, true)
  | _ => none

/-- With one more cell. What it holds at the start is in a new row. -/
private def Walk.add (c : Claim) (w : Walk) (cell : Cell) : Walk :=
  let number := w.layout.width
  let row := w.s.next
  let more (rows : Rows) : Rows := .of ((List.range number).map rows ++ [row])
  let bytes := if cell.word then [] else [row]
  let slot : Slot := ⟨cell, number, cell.most c false, cell.most c true⟩
  { w with
    s := { w.s with
      places := w.s.places.map fun p => { p with row := more p.row }
      next := row + 1
      known := bytes.map (.within · 255#32) ++ w.s.known
      facts := ownBytes bytes w.s.facts }
    row := more w.row
    cells := w.cells ++ [cell]
    layout := { width := number + 1, slots := w.layout.slots.add slot (key cell.reg.toNat cell.offset) } }

/-- These bytes, from the constant `plus` on. -/
private def bytesFrom (plus : Word) (n : Nat) : List Word := (List.range n).map fun k => plus + .ofNat 32 k

/--
With the cells that the next instruction needs and that are not there, if the claim allows them. Whether two cells
can have a byte in common does not matter here.
-/
private def Walk.widen (c : Claim) (at' : Index (Encoded × Nat)) (w : Walk) : Walk :=
  match w.access at' with
  | none => w
  | some (base, plus, size, store) =>
    let reg : Reg := .ofNat 5 base
    let bytes := bytesFrom plus size
    let split := size < 4 || bytes.any fun byte => w.single.contains (base, byte)
    let needed : List Cell := if split then bytes.map (⟨reg, ·, false⟩) else [⟨reg, plus, true⟩]
    let missing := needed.filter fun cell => (w.layout.find base cell.offset).all (·.cell != cell)
    if 32 ≤ base || missing.isEmpty || !(Cell.mk reg plus false).allowed c store size then w
    else
      let w := missing.foldl (Walk.add c) w
      if !split then w
      else
        let mixed := w.cells.filter fun cell =>
          cell.word && cell.reg == reg && bytes.any fun byte => (byte - cell.offset).toNat < 4
        let single := (bytes ++ mixed.flatMap fun cell => bytesFrom cell.offset 4).map (base, ·)
        { w with single := (single ++ w.single).eraseDups, again := w.again || !mixed.isEmpty }

/-- Why there is no cell for this load or store. -/
private def Walk.noCell (c : Claim) (w : Walk) (base : Nat) (plus : Word) (size : Nat) (store : Bool) : String :=
  let use := if store then "stores to" else "loads from"
  let reg : Reg := .ofNat 5 base
  let bytes (cell : Cell) (n : Nat) : String :=
    (if n == 1 then "the byte" else if n == 2 then "the two bytes" else "the four bytes") ++ s!" at {cell.text}"
  let cell : Cell := ⟨reg, plus, false⟩
  let there := s!"{use} {bytes cell size}"
  let parts := c.memory.filter (cell.inside c.assume · size)
  if 32 ≤ base then s!"{use} an address that is not a register's first value plus a constant"
  else if parts.isEmpty then
    s!"{there}, and the claim names no part of memory that has {if size == 1 then "it" else "all of them"}"
  else if store && parts.all (·.access == .read) then s!"{there}, which the claim only lets the code read"
  else if !cell.aligned c.assume size then s!"{there}, and no condition says that this is a multiple of {size}"
  else
    let own := w.cells.filter fun cell => cell.reg == reg && (cell.offset - plus).toNat < size
    let other := w.cells.find? fun other =>
      !own.contains other && own.any fun cell => !isApart (apartSets c [cell, other]) 3 0
    let used := other.elim "a part of them" fun cell => bytes cell cell.size
    s!"{there}. Another load or store uses {used}, and no condition keeps the two apart, " ++
      "so Matchmark cannot say what the store changes"

/-- Why the places cannot go on at the instruction that this run has got to. -/
private def Run.stuck (c : Claim) (side : String) (code : List Encoded) (w : Walk) (run : Run) : String :=
  let word := code.getD run.index (.word 0#32)
  let why := match word.decode with
    | none => "which the model does not cover"
    | some i =>
      if let some reason := memoryObstacle c i then "which " ++ reason
      -- perhaps this run stays in the code, but a branch has two ways
      else if code.length ≤ run.index + 1 then "which can lead out of the code"
      else if let some (base, plus, size, store) := w.access (lines code) then
        "which " ++ w.noCell c base plus size store
      -- inside the code all other calculations go on, and so do these if both numbers are the same in every run
      else if word.needsM then
        "which multiplies or divides numbers that depend on the input. " ++
          "Matchmark cannot prove that such code does the same"
      else "which can lead out of the code"
  s!"With {Show.input c run.input}, the {side} code gets to instruction {run.index + 1}, {word.toHex}, {why}."

/-- Why the search for a plan ends without one. -/
private structure Stop where
  why : String
  /-- the bytes that have to be cells of their own, if the search for the cells has to begin again -/
  single : Option (List (Nat × Word)) := none

private def Walk.stop (w : Walk) (why : String) : Stop := { why, single := if w.again then some w.single else none }

/--
The plan for one side, and what comes out of following it. A place where no test run is any more is given up
if it has come back to the start of a loop, or if a proof does not cover what it does next. With `more`, the
walk takes further cells.
-/
private def planFrom (c : Claim) (side : String) (code : List Encoded) (more : Bool) (began : Walk)
    (inputs : List Input) : Except Stop (List Nat × Walk) := do
  let at' := lines code
  let heads := heads code
  let limit := stepLimit code
  let mut w := began
  let mut runs := inputs.map Run.start
  let mut seen : List Nat := []
  let mut plan : List Nat := []
  -- the steps since a place was given up, and all of them
  let mut count := 0
  let mut steps := 0
  while true do
    let index := (w.s.places.head?.map (·.index)).getD code.length
    if code.length ≤ index then break
    let (here, others) := runs.partition (·.index == index)
    let again := here.isEmpty && seen.contains index
    if more && !again then w := w.widen c at'
    match if again then none else w.s.step code at' w.layout with
    | none =>
      if let run :: _ := here then throw (w.stop (run.stuck c side code w))
      plan := count :: plan
      w := { w with s := w.s.giveUp code }
      count := 0
    | some after =>
      let moved := here.filterMap (·.next c code)
      if let some run := moved.find? (limit < ·.steps) then
        throw <| w.stop <| s!"With {Show.input c run.input}, the {side} code does not return within {limit} " ++
          "steps, and a proof has to follow every step."
      -- the places go both ways at a branch, so they take more steps than a run
      if max (4 * searchStepLimit) code.length ≤ steps then
        throw (w.stop s!"The {side} code can take so many ways that Matchmark does not follow all of them.")
      if heads.contains index then seen := seen.insert index
      w := { w with s := after }
      runs := moved ++ others
      count := count + 1
      steps := steps + 1
  return ((count :: plan).reverse, w)

/--
The plans for these cells, and with `more` for those that the code needs besides. Then the bytes `single` are cells
of their own.
-/
private def plansWith (c : Claim) (cells : List Cell) (more : Bool) (inputs : List Input)
    (single : List (Nat × Word) := []) : Except Stop Plans := do
  let layout := layout c cells
  let bytes := byteRows 32 cells
  let s := start layout.width c.assume bytes
  let some a := Paths.start c.left s (ownBytes bytes .empty) | throw { why := "The left side is empty." }
  let (left, w) ← planFrom c "left" c.left more { s := a, row := s.row, cells, layout, single } inputs
  let some b := Paths.start c.right (w.s.state w.row) w.s.facts | throw { why := "The right side is empty." }
  let (right, w) ← planFrom c "right" c.right more { w with s := b } inputs
  if w.again then throw (w.stop "")
  return { cells := w.cells, left, right }

/-- The cells that the code needs, and the plans for them. Each round has more bytes as cells of their own. -/
private partial def findCells (c : Claim) (inputs : List Input) (single : List (Nat × Word)) : Except String Plans :=
  match plansWith c [] true inputs single with
  | .ok found => .ok found
  | .error { single := some single, .. } => findCells c inputs single
  | .error stop => .error stop.why

/--
The cells, and a plan for each side with which all of these inputs get to the end. The error says why there is
none. The inputs have to meet the conditions.
-/
def plans (c : Claim) (inputs : List Input) : Except String Plans := do
  let found ← findCells c inputs []
  let cells := found.cells.mergeSort fun a b => a.order ≤ b.order
  let sets := apartSets c cells
  let all := members (fun _ => true) cells
  if grid 0 cells && (List.range cells.length).all (isApart sets all) then return { found with cells }
  -- the layout of these cells does not allow every store, so a place that comes to one of the others does not go on
  (plansWith c cells false inputs).mapError (·.why)

end Matchmark.Prove.Sat
