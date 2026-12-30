/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Std.Data.HashMap
import Matchmark.Prove.Obstacle
import Matchmark.Prove.Sat.Apart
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

An address can depend on the input, as in `table[x & 15]`. Then the test run that is there says which part of memory
has it, and all numbers of that part become the table of this load or store.

Nothing here is trusted, and nothing is proved about it: with a bad plan there is just no proof.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- What `problem` needs besides the claim. -/
structure Plans where
  cells : List Cell
  left : Plan
  right : Plan
  deriving DecidableEq, Repr

/-- A plan as Lean source. -/
def Plan.source (p : Plan) : String :=
  let part (a : Apart) := s!"⟨{a.first}, {a.last}, {a.reg}, {a.down}⟩"
  let table (t : Table) := s!"⟨{t.index}, {t.reg.toNat}#5, {t.first.toNat}#32, {t.count}⟩"
  s!"⟨{p.steps}, {p.turns}, {p.apart.map part}, {p.split}, {p.tables.map table}⟩"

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

/--
One instruction further. A run that has returned is behind the last instruction, like a place. `none` means that the
model does not cover what happens, or that the run leaves the code.
-/
private def Run.next (c : Claim) (code : List Encoded) (run : Run) : Option Run :=
  let at' (index : Nat) (r : Regs) (mem : Mem) : Run :=
    { run with index, values := .ofFn fun i : Fin 32 => r (.ofFin i), mem, steps := run.steps + 1 }
  match RV32.step code (c.parts run.input.regs) run.index ⟨fun i => run.values.getD i.toNat 0#32, run.mem⟩ with
  | none => none
  -- past the last instruction the run has left the code, and has not returned
  | some (.at index s) => if index < code.length then some (at' index s.regs s.mem) else none
  | some (.exit e) => some (at' code.length e.regs e.mem)

/-- What the register or cell with this number holds. -/
private def Run.number (run : Run) (cells : List Cell) (reg : Nat) : Word :=
  if reg < 32 then run.values.getD reg 0#32
  else match cells[reg - 32]? with
    | some cell => readMem run.mem (run.input.regs cell.reg + cell.offset) cell.size
    | none => 0#32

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
    layout := { w.layout with width := number + 1, slots := w.layout.slots.add slot (key cell.reg.toNat cell.offset) } }

/-- These bytes, from the constant `plus` on. -/
private def bytesFrom (plus : Word) (n : Nat) : List Word := (List.range n).map fun k => plus + .ofNat 32 k

/--
With the cells for this load or store that are not there, if the claim allows them. Whether two cells can have a byte
in common does not matter here.
-/
private def Walk.cover (c : Claim) (w : Walk) (base : Nat) (plus : Word) (size : Nat) (store : Bool) : Walk :=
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
      let mixed := w.cells.any fun cell =>
        cell.word && cell.reg == reg && bytes.any fun byte => (byte - cell.offset).toNat < 4
      { w with single := (bytes.map (base, ·) ++ w.single).eraseDups, again := w.again || mixed }

/-- The table for the next instruction, if its address is not known. -/
private def Walk.table (w : Walk) (base : Nat) : Option Table := do
  let p ← w.s.places.head?
  if base < 32 then none else w.layout.tables.find? (·.index == p.index)

/-- With the cells that the next instruction needs: the one that it names, or all of its table. -/
private def Walk.widen (c : Claim) (at' : Index (Encoded × Nat)) (w : Walk) : Walk :=
  match w.access at' with
  | none => w
  | some (base, plus, size, store) =>
    match w.table base with
    | none => w.cover c base plus size store
    | some t => (bytesFrom 0#32 t.count).foldl (init := w) fun w j =>
        w.cover c t.reg.toNat (t.first + j * .ofNat 32 size) size store

/-- The most numbers of a table from which a load or store takes one. -/
def tableLimit : Nat := 256

/-- The address of the load or store that comes next in this run. -/
private def Run.address (run : Run) (code : List Encoded) : Word :=
  match (code.getD run.index (.word 0#32)).decode with
  | some (.load _ _ rs1 offset) | some (.store _ rs1 _ offset) => run.values.getD rs1.toNat 0#32 + offset
  | _ => 0#32

/-- The part of memory with these bytes in this run, and how far behind its start they are. -/
private def Run.part (c : Claim) (run : Run) (address : Word) (size : Nat) (store : Bool) : Option (Part × Word) :=
  let there := c.memory.filter fun part => (part.region run.input.regs).Has address size
  -- two parts can have a byte in common
  (there.find? fun part => !store || part.access != .read).orElse (fun _ => there.head?) |>.map fun part =>
    (part, address - (part.region run.input.regs).base)

/-- All numbers of this size in the part, as a table for instruction `index`. -/
private def tableOf (c : Claim) (index : Nat) (part : Part) (size : Nat) : Table :=
  let first := firstByte c.assume part
  let before := (size - first.offset.toNat % size) % size
  { index, reg := first.reg, first := first.offset + .ofNat 32 before, count := (part.size - before) / size }

/-- Whether the number at this address is one of the table. -/
private def Table.has (t : Table) (r : Regs) (address : Word) (size : Nat) : Bool :=
  let distance := (address - (r t.reg + t.first)).toNat
  distance < t.count * size && distance % size == 0

/-- Why there is no cell for this load or store. -/
private def Walk.noCell (c : Claim) (w : Walk) (base : Nat) (plus : Word) (size : Nat) (store : Bool) : String :=
  let use := if store then "stores to" else "loads from"
  let reg : Reg := .ofNat 5 base
  let bytes (cell : Cell) (n : Nat) : String :=
    (if n == 1 then "the byte" else if n == 2 then "the two bytes" else "the four bytes") ++ s!" at {cell.text}"
  let cell : Cell := ⟨reg, plus, false⟩
  let there := s!"{use} {bytes cell size}"
  let parts := c.memory.filter (cell.inside c.assume · size)
  if parts.isEmpty then
    s!"{there}, and the claim names no part of memory that has {if size == 1 then "it" else "all of them"}"
  else if store && parts.all (·.access == .read) then s!"{there}, which the claim only lets the code read"
  else if !cell.aligned c.assume size then s!"{there}, and no condition says that this is a multiple of {size}"
  else
    let own := w.cells.filter fun cell => cell.reg == reg && (cell.offset - plus).toNat < size
    let other := w.cells.find? fun other => own.any fun cell => !isApart (apartSets c [cell, other]) 3 0
    let used := other.elim "a part of them" fun cell => bytes cell cell.size
    s!"{there}. Another load or store uses {used}, and no condition keeps the two apart, " ++
      "so Matchmark cannot say what the store changes"

/-- Why the places, or this run itself, cannot go on at the instruction that the run has got to. -/
private def Run.stuck (c : Claim) (side : String) (code : List Encoded) (w : Walk) (run : Run) : String :=
  let word := code.getD run.index (.word 0#32)
  let why := match word.decode with
    | none => "which the model does not cover"
    | some i =>
      if let some reason := memoryObstacle c i then "which " ++ reason
      else if leaves i then "which leads out of the code"
      else if let some (base, plus, size, store) := w.access (lines code) then
        if base < 32 then "which " ++ w.noCell c base plus size store else noTable size store
      -- all other calculations go on, and so do these if both numbers are the same in every run
      else "which multiplies or divides numbers that depend on the input. " ++
        "Matchmark cannot prove that such code does the same"
  s!"With {Show.input c run.input}, the {side} code gets to instruction {run.index + 1}, {word.toHex}, {why}."
where
  /-- why no table has the address, which depends on the input -/
  noTable (size : Nat) (store : Bool) : String :=
    let address := run.address code
    match run.part c address size store with
    | none =>
      s!"which {if store then "stores to" else "loads from"} 0x{address.toHex}, and the claim names no part of " ++
        s!"memory that has {if size == 1 then "this byte" else "all of these bytes"}"
    | some (part, behind) =>
      let first := firstByte c.assume part
      let table := tableOf c run.index part size
      if tableLimit < table.count then
        s!"which chooses between {table.count} numbers in memory. Matchmark goes through at most {tableLimit}"
      else if w.layout.tables.any fun t => t.index == run.index && t != table then
        "whose address is not in the same part of memory in every run. Matchmark cannot prove that such code does " ++
          "the same"
      else "which " ++ w.noCell c first.reg.toNat (first.offset + behind) size store
  leaves : Instr → Bool
    | .branch .. | .jump _ => (run.next c code).isNone
    | _ => code.length ≤ run.index + 1

/-- Why the search for a plan ends without one. -/
private structure Stop where
  why : String
  /-- the bytes that have to be cells of their own, if the search for the cells has to begin again -/
  single : Option (List (Nat × Word)) := none
  /-- what the plan needs for the walk to get further, and how far it is -/
  hints : Option (Hints × Walk) := none
  /-- The walk is too long. -/
  long : Bool := false

private def Walk.stop (w : Walk) (why : String) : Stop := { why, single := if w.again then some w.single else none }

private def Plan.hints (plan : Plan) : Hints := { apart := plan.apart, split := plan.split, tables := plan.tables }

/-- The hints with a table for the next instruction of this run, if there is none and the claim has the numbers. -/
private def Hints.withTable (hints : Hints) (c : Claim) (code : List Encoded) (run : Run) (size : Nat)
    (store : Bool) : Option Hints := do
  let (part, _) ← run.part c (run.address code) size store
  let table := tableOf c run.index part size
  if tableLimit < table.count || hints.tables.any (·.index == run.index) then none
  else some { hints with tables := hints.tables ++ [table] }

/-- Whether the instruction with this turn is in the part of the code where `a` keeps places apart. -/
private def Apart.covers (a : Apart) (turn : Nat) : Bool := a.first ≤ turn && turn ≤ a.last

/--
The most rows that a walk makes. A loop that stores gets a cell more in each round, and each round has rows for all
cells, so a walk along a long buffer would take minutes and leave a problem that no proof gets through.
-/
def rowLimit : Nat := 2 ^ 16

/-- How many steps to follow on one side until each place is given up, and what comes out of that. -/
private def follow (c : Claim) (side : String) (code : List Encoded) (plan : Plan) (more : Bool) (began : Walk)
    (inputs : List Input) : Except Stop (List Nat × Walk) := do
  let at' := lines code
  let ways := ways code
  -- every loop has an instruction to which a branch or a jump goes back
  let heads := (jumpsBack ways).map (·.2)
  let turns := plan.turns.toArray
  let turn (index : Nat) : Nat := turns.getD index index
  let limit := stepLimit code
  let mut w := began
  let mut trace : Trace := {}
  let mut runs := inputs.map Run.start
  -- the places that were at the start of a loop, each with its instruction and its turn
  let mut seen : List (Nat × Nat) := []
  let mut found : List Nat := []
  -- the steps since a place was given up, and all of them
  let mut count := 0
  let mut steps := 0
  while true do
    let some place := w.s.places.head? | break
    let index := place.index
    if code.length ≤ index then break
    let covering := plan.apart.filter (·.covers (turn index))
    let (here, others) := runs.partition fun run =>
      run.index == index && covering.all fun a =>
        let (base, plus) := Total.origin w.s.sums (place.row a.reg)
        32 ≤ base || run.number w.cells a.reg == (if base = 0 then plus else run.input.regs (.ofNat 5 base) + plus)
    let known := seen.contains (index, place.turn) ||
      seen.any (·.1 == index) && !covering.any fun a => runs.any fun run => a.covers (turn run.index)
    let again := here.isEmpty && known
    if more && !again then w := w.widen c at'
    match if again then none else w.s.step code at' w.layout plan.order with
    | none =>
      if let run :: _ := here then
        let stop := w.stop (run.stuck c side code w)
        let hints := match w.access at' with
          | none => none
          | some (row, _, size, store) =>
            if row < 32 || w.again then none
            else
              let (turns, loops) := allTurns code
              trace.hints w.s turns loops plan.hints place row <|> plan.hints.withTable c code run size store
        throw { stop with hints := hints.map (·, w) }
      found := count :: found
      w := { w with s := w.s.giveUp code plan.order }
      count := 0
    | some after =>
      if let some run := here.find? (·.next c code |>.isNone) then
        throw <| w.stop <| run.stuck c side code w
      if let some (base, _, size, _) := w.access at' then
        if let some table := w.table base then
          if let some run := here.find? fun run => !table.has run.input.regs (run.address code) size then
            throw <| w.stop <| run.stuck c side code w
      let moved := here.filterMap (·.next c code)
      if let some run := moved.find? (limit < ·.steps) then
        throw <| w.stop <| s!"With {Show.input c run.input}, the {side} code does not return within {limit} " ++
          "steps, and a proof has to follow every step."
      -- the places go both ways at a branch, so they take more steps than a run
      if max (4 * searchStepLimit) code.length ≤ steps then
        let why := s!"The {side} code can take so many ways that Matchmark does not follow all of them."
        throw { w.stop why with long := true }
      if rowLimit < w.s.next then
        let why := s!"The {side} code changes so much on its way that Matchmark does not follow all of it: " ++
          s!"{steps} steps, with {w.cells.length} places in memory."
        throw { w.stop why with long := true }
      if heads.contains index then
        seen := seen.insert (index, place.turn)
        trace := trace.start place
      trace := trace.step ((at'.find index).bind Encoded.decode) (ways.getD index []) w.layout.width w.s after
      w := { w with s := after }
      runs := moved ++ others
      count := count + 1
      steps := steps + 1
  return ((count :: found).reverse, w)

/-- How often the walk along one side begins at most, with more and more hints. Tables do not count. -/
private def walkLimit : Nat := 16

/--
The plan for one side, and what comes out of following it. A place where no test run is any more is given up
if it has come back to the start of a loop, or if a proof does not cover what it does next. With `more`, the
walk takes further cells. The plan has at least these hints.
-/
private def planFrom (c : Claim) (side : String) (code : List Encoded) (hints : Hints) (more : Bool) (began : Walk)
    (inputs : List Input) : Except Stop (Plan × Walk) := do
  let mut hints := hints
  let mut began := began
  let mut first : Option Stop := none
  let mut rounds := 0
  -- each load or store gets a table once at most
  for _ in [0:walkLimit + code.length] do
    let turns := if hints.apart.isEmpty then turns code else (allTurns code).1
    let plan : Plan := { steps := [], turns, apart := hints.apart, split := hints.split, tables := hints.tables }
    let began' := { began with layout := { began.layout with tables := hints.tables } }
    match follow c side code plan more began' inputs with
    | .ok (steps, w) => return ({ plan with steps }, w)
    | .error stop =>
      let some (hints', w) := stop.hints | throw (if stop.long then first.getD stop else stop)
      first := first.or (some stop)
      if hints'.tables.length == hints.tables.length then rounds := rounds + 1
      if rounds == walkLimit then break
      hints := hints'
      -- each cell keeps its number
      began := { (w.cells.drop began.cells.length).foldl (Walk.add c) began with single := w.single }
  throw (first.getD { why := "" })

/--
The plans for these cells, and with `more` for those that the code needs besides. Then the bytes `single` are cells
of their own. The plans have at least these hints.
-/
private def plansWith (c : Claim) (cells : List Cell) (more : Bool) (inputs : List Input)
    (single : List (Nat × Word) := []) (hints : Hints × Hints := ({}, {})) : Except Stop Plans := do
  let layout := layout c cells
  let bytes := byteRows 32 cells
  let s := start layout.width c.assume bytes
  let some a := Paths.start c.left s (ownBytes bytes .empty) | throw { why := "The left side is empty." }
  let (left, w) ← planFrom c "left" c.left hints.1 more { s := a, row := s.row, cells, layout, single } inputs
  let some b := Paths.start c.right (w.s.state w.row) w.s.facts | throw { why := "The right side is empty." }
  let (right, w) ← planFrom c "right" c.right hints.2 more { w with s := b } inputs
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
  let sorted (plan : Plan) : Plan := { plan with apart := plan.apart.map fun a =>
    if a.reg < 32 then a
    else { a with reg := 32 + (found.cells[a.reg - 32]?.elim 0 fun cell => cells.idxOf cell) } }
  let (left, right) := (sorted found.left, sorted found.right)
  if grid 0 cells && (List.range cells.length).all (isApart sets all) then return { cells, left, right }
  -- the layout of these cells does not allow every store, so a place that comes to one of the others does not go on
  (plansWith c cells false inputs [] (left.hints, right.hints)).mapError (·.why)

end Matchmark.Prove.Sat
