/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Elf

/-!
# Claims from two compiled files

`claim` proposes a claim about a function that two ELF files have. Code without calls gets a claim of format 1 or 2.
Code that calls other functions gets one of format 3: a function that both files have is only named, and the code of
the others becomes a part of the claim.

What a function reads, returns and needs of the stack is found by following its instructions, in four steps:

1. `Places.body` finds the instructions of a function and where each leads.
2. `neverReturn` finds the functions that never come back. Nothing behind a call of one of them is followed.
3. `Body.offsets` follows the addresses in the stack from the first instruction on, and `Body.live` follows the
   registers that are read back to it.
4. `Known.of` does so for all functions that can be reached, until nothing changes.

No verdict rests on this file: an answer is about the claim file, and `matchmark show` prints what it says.
`docs/claim-file.md` describes the result.
-/

set_option autoImplicit false

namespace Matchmark.Elf

open RV32 (Encoded Reg)

/-! ## Functions and their addresses -/

/-- Compilers move rarely used code of a function `f` to `f.cold`. It uses the stack frame of `f` and jumps back. -/
def isCold (name : String) : Bool := (name.splitOn ".cold").length > 1

/-- The functions of a file, by address and by name. In an object file, addresses count from the start of a section. -/
structure Places where
  file : File
  /-- The key is a section, 0 in a linked file, and an address. -/
  at_ : Std.HashMap (Nat × Nat) (Array Symbol) := {}
  named : Std.HashMap (Nat × String) (Array Symbol) := {}
  cold : Array Symbol := #[]

/-- The addresses of which section a symbol belongs to. The addresses of a linked file are all of one kind. -/
def File.space (f : File) (s : Symbol) : Nat := if f.linked then 0 else s.«section»

/--
Collects the function symbols. Global symbols without a type count too, if no function symbol has their address:
functions in assembly code can lack the type, and so do those whose address only the linker was told.
-/
def Places.of (f : File) : Parse Places := do
  let functions ← f.symbols 2
  let others := (← f.symbols 0).filter fun s => s.isGlobal && !s.name.isEmpty &&
    (s.«section» == 0xfff1 || (f.sections[s.«section»]?.any (·.flags / 4 % 2 == 1)))
  let mut result : Places := { file := f, cold := functions.filter (isCold ·.name) }
  let mut typed : Std.HashSet (Nat × Nat) := {}
  for s in functions do typed := typed.insert (f.space s, s.address)
  for s in functions ++ others.filter fun s => !typed.contains (f.space s, s.address) do
    let place := (f.space s, s.address)
    result := { result with
      at_ := result.at_.insert place ((result.at_[place]?.getD #[]).push s)
      named := result.named.insert (place.1, s.name) ((result.named[(place.1, s.name)]?.getD #[]).push s) }
  return result

/-- The only address of a function with this name. -/
def Places.address (p : Places) (space : Nat) (name : String) : Option Nat := do
  let symbols ← p.named[(space, name)]?
  let first ← symbols[0]?
  if symbols.all (·.address == first.address) then some first.address else none

/-! ## The instructions of a function -/

/-- A set of registers, one bit for each. -/
abbrev RegSet := UInt32

def RegSet.of (regs : List Nat) : RegSet := regs.foldl (fun set r => set ||| ((1 : UInt32) <<< r.toUInt32)) 0
def RegSet.has (set : RegSet) (r : Nat) : Bool := (set >>> r.toUInt32) &&& 1 == 1
def RegSet.without (set other : RegSet) : RegSet := set &&& ~~~other
def RegSet.regs (set : RegSet) : List Reg := (List.range 32).filter (RegSet.has set) |>.map (BitVec.ofNat 5 ·)

/-- `a0` to `a7` -/
def argumentRegs : RegSet := RegSet.of (List.range' 10 8)
/-- `a0` and `a1` -/
def resultRegs : RegSet := RegSet.of [10, 11]
/-- What a call can change: `ra`, `t0` to `t6` and `a0` to `a7`. -/
def changedByCalls : RegSet := RegSet.of ([1, 5, 6, 7] ++ List.range' 10 8 ++ List.range' 28 4)

/-- Where a run goes on after an instruction. -/
inductive Way
  /-- at the line with this number -/
  | to (line : Nat)
  /-- in the function that begins at this address, and then at this line. A jump to a function has no such line. -/
  | call (address : Nat) (back : Option Nat)
  | ret
  /-- somewhere that is not followed. With a line, the function can only go on there. -/
  | lost (back : Option Nat)
  deriving Repr

/-- An instruction of a function. -/
structure Line where
  address : Nat
  code : Encoded
  decoded : Option RV32.Instr
  reads : RegSet
  writes : RegSet
  ways : List Way

/-- The instructions of a function, with those of its cold part. -/
structure Body where
  pieces : List Calls.Piece
  lines : Array Line
  /-- The calls that lead to no function: the address of each, and where it leads. -/
  astray : List (Nat × Nat) := []

/-- The address that is this far away. Addresses go round after the last one. -/
def away (address : Nat) (offset : RV32.Word) : Nat := (BitVec.ofNat 32 address + offset).toNat

/-- What an instruction reads and writes, and if the run can go on behind it. -/
def effect (code : Encoded) (decoded : Option RV32.Instr) : RegSet × RegSet × Bool :=
  let set (regs : List Reg) := RegSet.of (regs.map (·.toNat))
  match decoded with
  | some (.reg _ rd a b) => (set [a, b], set [rd], true)
  | some (.imm _ rd a _) | some (.load _ rd a _) => (set [a], set [rd], true)
  | some (.lui rd _) => (0, set [rd], true)
  | some (.store _ a b _) => (set [a, b], 0, true)
  | some (.branch _ a b _) => (set [a, b], 0, true)
  | some (.jump _) | some .ret => (0, 0, false)
  | none => match code with
    -- `auipc` and `fence` are outside of the model, but it is known what they do to the registers
    | .word w => if w &&& 0x7f#32 == 0x17#32 then (0, set [w.extractLsb' 7 5], true)
      else (0, 0, w &&& 0x7f#32 == 0x0f#32)
    | .half _ => (0, 0, false)

/--
If the function can only go on right behind an instruction outside of the model, whatever else that does: the call of a
function whose address is in a register, `ecall`, `wfi`, and those for control registers, atomic memory access and
floating point.
-/
def isPassed : Encoded → Bool
  | .half h => h &&& 0xf07f#16 == 0x9002#16 && h != 0x9002#16
  | .word w =>
    let opcode := w &&& 0x7f#32
    w &&& 0x7fff#32 == 0x00e7#32 || w == 0x00000073#32 || w == 0x10500073#32 ||
      (opcode == 0x73#32 && w &&& 0x3000#32 != 0) ||
      [0x07#32, 0x27#32, 0x2f#32, 0x43#32, 0x47#32, 0x4b#32, 0x4f#32, 0x53#32].contains opcode

/--
Makes the lines of a function from its pieces of code. `isFunction` says if a function begins at an address.
-/
def Body.of (pieces : List Calls.Piece) (isFunction : Nat → Bool) : Body := Id.run do
  let mut all : Array (Nat × Encoded) := #[]
  let mut index : Std.HashMap Nat Nat := {}
  for piece in pieces do
    let mut address := piece.start.toNat
    for code in piece.code do
      index := index.insert address all.size
      all := all.push (address, code)
      address := address + code.size
  let starts := pieces.map (·.start.toNat)
  let mut astray := []
  let mut lines := #[]
  for (address, code) in all do
    let decoded := code.decode
    let (reads, writes, goesOn) := effect code decoded
    let next := index[address + code.size]?
    let jump (target : Nat) : Way := match index[target]? with
      | some line => .to line
      | none => if isFunction target then .call target none else .lost none
    let behind : Way := next.elim (.lost none) .to
    let mut ways := if goesOn then [behind] else []
    match decoded, Calls.callOffset code with
    | some (.branch _ _ _ offset), _ => ways := [behind, jump (away address offset)]
    | some (.jump offset), _ => ways := [jump (away address offset)]
    | some .ret, _ => ways := [.ret]
    | some _, _ => pure ()
    | none, some offset =>
      let target := away address offset
      if isFunction target || starts.contains target then ways := [.call target next]
      else
        ways := [.lost none]
        astray := (address, target) :: astray
    | none, none => unless goesOn do ways := [.lost (if isPassed code then next else none)]
    lines := lines.push { address, code, decoded, reads, writes, ways }
  return { pieces, lines, astray := astray.reverse }

/-- Where the jumps and branches of code lead that begins at this address, and with `calls` its calls too. -/
def jumps (start : Nat) (code : List Encoded) (calls : Bool := false) : List Nat := Id.run do
  let mut found := []
  let mut address := start
  for i in code do
    match i.decode, Calls.callOffset i with
    | some (.branch _ _ _ offset), _ | some (.jump offset), _ => found := away address offset :: found
    | none, some offset => if calls then found := away address offset :: found
    | _, _ => pure ()
    address := address + i.size
  return found

/-- The code of the function at an address, or why it cannot be read. -/
def Places.body (p : Places) (space address : Nat) : Parse Body := do
  let some symbols := p.at_[(space, address)]? | throw "no function begins there"
  let read (s : Symbol) : Parse Calls.Piece := return ⟨BitVec.ofNat 32 s.address, ← p.file.code s⟩
  let some first := symbols[0]? | throw "no function begins there"
  let start ← match symbols.findSome? fun s => (read s).toOption with
    | some piece => pure piece
    | none => read first
  let isFunction (a : Nat) := p.at_.contains (space, a)
  let mut pieces := [start]
  -- each round adds one cold part
  for _ in p.cold do
    let outside := pieces.flatMap fun piece => jumps piece.start.toNat piece.code
    let taken := pieces.map (·.start.toNat)
    let some cold := p.cold.find? fun s => p.file.space s == space && !taken.contains s.address &&
      outside.any (fun a => s.address ≤ a && a < s.address + s.size) | break
    pieces := pieces ++ [← read cold]
  return Body.of pieces isFunction

/--
For the name of each cold part, the name of the function that it belongs to. The name of the part alone does not show
that: its code is in the claim about the function, and nothing but the code of that claim leads there.
-/
def Places.partOf (p : Places) : Parse (Std.HashMap String String) := do
  if p.cold.isEmpty then return {}
  let functions ← p.file.symbols 2
  let ways := functions.flatMap fun s => match p.file.code s with
    | .error _ => #[]
    | .ok code => (jumps s.address code true).toArray.filterMap fun target =>
        if s.address ≤ target && target < s.address + s.size then none else some (s, target)
  let mut result := {}
  for part in p.cold do
    let owner := (part.name.splitOn ".cold").headD ""
    let space := p.file.space part
    unless functions.any (fun s => s.name == owner && p.file.space s == space) do continue
    let some address := p.address space owner | continue
    let .ok body := p.body space address | continue
    let own := body.pieces.map (·.start.toNat)
    if own.contains part.address && ways.all fun (from_, target) => own.contains from_.address ||
        p.file.space from_ != space || target < part.address || part.address + part.size ≤ target then
      result := result.insert part.name owner
  return result

/-! ## What one function does -/

/-- For each register, how far its address is from the `sp` of the start. `none` if it holds something else. -/
abbrev Offsets := Array (Option Int)

/-- How far each register is from the `sp` of the start, when a line is reached. `none` for one that never is. -/
def Body.offsets (body : Body) : Array (Option Offsets) := Id.run do
  let start : Offsets := (Array.replicate 32 none).set! 2 (some 0)
  let mut reached : Array (Option Offsets) := Array.replicate body.lines.size none
  let mut todo : List (Nat × Offsets) := [(0, start)]
  -- a line is followed again only if one of its 32 registers is no longer known, and adds at most two places
  for _ in [0:66 * body.lines.size + 1] do
    let (index, new) :: rest := todo | break
    todo := rest
    let some line := body.lines[index]? | continue
    let old := reached[index]?.join
    let state := match old with
      | none => new
      | some old => old.zipWith (fun x y => if x == y then x else none) new
    if old == some state then continue
    reached := reached.set! index (some state)
    let get (r : Reg) : Option Int := state[r.toNat]?.join
    let value : Option Int := match line.decoded with
      | some (.imm .add _ a offset) => (get a).map (· + offset.toInt)
      | some (.reg .add _ a b) => if a == 0#5 then get b else if b == 0#5 then get a else none
      | _ => none
    let mut after := state
    for r in RegSet.regs line.writes do
      unless r == 0#5 do after := after.set! r.toNat value
    for way in line.ways do
      match way with
      | .to next => todo := (next, after) :: todo
      | .call _ (some next) =>
        todo := (next, after.mapIdx fun r x => if RegSet.has changedByCalls r then none else x) :: todo
      | _ => pure ()
  return reached

/-- The registers that count when a run is at a place, each because of something that comes later. -/
structure Live where
  /-- An instruction reads it. -/
  read : RegSet := 0
  /-- Something reads it perhaps. -/
  mayRead : RegSet := 0
  /-- It is still there when the function returns. -/
  returned : RegSet := 0
  deriving BEq, Inhabited

def Live.or (a b : Live) : Live := ⟨a.read ||| b.read, a.mayRead ||| b.mayRead, a.returned ||| b.returned⟩
def Live.without (a : Live) (s : RegSet) : Live :=
  ⟨RegSet.without a.read s, RegSet.without a.mayRead s, RegSet.without a.returned s⟩

/-- What the callers of a function have to know about it. -/
structure Summary where
  /-- the registers that count at its first instruction -/
  live : Live := {}
  /-- the words of the stack of its caller that it uses, counted from `sp` -/
  words : List Nat := []
  deriving BEq, Inhabited

/-- What is known about a function without its code: it may read every argument. -/
def Summary.unknown : Summary := { live := { mayRead := argumentRegs } }

/--
A function with a variable number of arguments stores all registers that may hold one next to those on the stack.
That does not tell that its caller set them.
-/
def savesArgument (line : Line) (offsets : Option Offsets) : RegSet :=
  match line.decoded, offsets with
  | some (.store .word a b offset), some known =>
    if RegSet.has argumentRegs b.toNat && a != b &&
        (known[a.toNat]?.join.map (· + offset.toInt)) == some (4 * (b.toNat : Int) - 72) then
      RegSet.of [b.toNat] else 0
  | _, _ => 0

/-- What counts right after the call or jump of a line to another function. -/
def afterCall (live : Array Live) : Option Nat → Live
  | some back => live[back]?.getD {}
  | none => { returned := resultRegs }

/--
The registers that count at each line. `summary` describes the functions that are called, and `lost` says what counts
where a run is not followed.
-/
def Body.live (body : Body) (offsets : Array (Option Offsets)) (summary : Nat → Summary) (lost : Live) : Array Live :=
    Id.run do
  let mut live : Array Live := Array.replicate body.lines.size {}
  -- each round but the last adds a register to a line
  for _ in [0:96 * body.lines.size + 1] do
    let mut changed := false
    for i in (List.range body.lines.size).reverse do
      let some line := body.lines[i]? | continue
      let mut after : Live := {}
      for way in line.ways do
        after := after.or <| match way with
          | .to next => live[next]?.getD {}
          | .ret => { returned := resultRegs }
          | .lost _ => lost
          | .call address back =>
            let called := (summary address).live
            let later := afterCall live back
            -- a register that the function returns as it was counts if it does so after the call
            let through : Live := {
              mayRead := called.returned &&& (later.read ||| later.mayRead)
              returned := called.returned &&& later.returned }
            (Live.or { called with returned := 0 } through).or
              (if back.isSome then later.without changedByCalls else {})
      let saved := savesArgument line (offsets[i]?.join)
      let before := (after.without line.writes).or { read := RegSet.without line.reads saved, mayRead := saved }
      if live[i]? != some before then
        live := live.set! i before
        changed := true
    unless changed do break
  return live

/-- How many bytes below the `sp` of the start the code gets. `none` if `sp` cannot be followed. -/
def lowest (offsets : Array (Option Offsets)) : Option Nat := Id.run do
  let mut low : Int := 0
  for known in offsets do
    if let some known := known then
      let some sp := known[2]?.join | return none
      low := min low sp
  return some (-low).toNat

/--
How many bytes below the `sp` of the start the code takes for a stack frame: the lowest point that `sp` gets
to. `none` means that the code changes `sp` in a way that is not read here, so no frame can be named.

Constants added to `sp` are followed, and so are copies of such an address in another register. A place that the code
gets to with two different `sp`, such as a loop that lowers it in each round, gives `none`.
-/
def frame (code : List Encoded) : Option Nat :=
  lowest (Body.of [⟨0#32, code⟩] fun _ => false).offsets

/-! ## All functions that can be reached -/

/-- How much stack a function is given if its code does not tell. -/
def unknownStack : Nat := 4096

/-- The calls of a line: the address of each function, and where the run goes on after it. -/
def Line.calls (line : Line) : List (Nat × Option Nat) :=
  line.ways.filterMap fun | .call address back => some (address, back) | _ => none

/--
If a path from the first instruction returns. `returns` says it for the functions that are called, and a path that gets
to a place that is not known counts as one that does.
-/
def Body.returns (body : Body) (returns : Nat → Bool) : Bool := Id.run do
  let mut seen := Array.replicate body.lines.size false
  let mut todo := [0]
  -- a line is followed once, and adds at most two places
  for _ in [0:2 * body.lines.size + 1] do
    let index :: rest := todo | break
    todo := rest
    if seen[index]? == some true then continue
    let some line := body.lines[index]? | return true
    seen := seen.set! index true
    for way in line.ways do
      match way with
      | .to next | .lost (some next) => todo := next :: todo
      | .ret | .lost none => return true
      | .call address back => if returns address then
          let some next := back | return true
          todo := next :: todo
  return false

/-- The body without the ways that go on after a call of a function that never returns: such a call is like a jump. -/
def Body.upTo (body : Body) (never : Std.HashSet Nat) : Body :=
  { body with lines := body.lines.map fun line => { line with ways := line.ways.map fun
      | .call address back => .call address (if never.contains address then none else back)
      | way => way } }

/-- A body, with what is known about its registers. -/
structure Followed where
  body : Body
  offsets : Array (Option Offsets)

/-- Follows a body up to the calls of functions that never return. -/
def Body.follow (body : Body) (never : Std.HashSet Nat) : Followed :=
  let body := body.upTo never
  ⟨body, body.offsets⟩

/-- The words of the stack of its caller that a function uses, itself or through the functions that it calls. -/
def Followed.words (f : Followed) (summary : Nat → Summary) : List Nat := Id.run do
  let mut words : List Nat := []
  for (line, known) in f.body.lines.zip f.offsets do
    let some known := known | continue
    let used : Option (Int × Nat) := match line.decoded with
      | some (.load op _ a offset) => (known[a.toNat]?.join).map fun at_ => (at_ + offset.toInt, op.size)
      | some (.store op a _ offset) => (known[a.toNat]?.join).map fun at_ => (at_ + offset.toInt, op.size)
      | _ => none
    if let some (first, size) := used then
      let (low, high) := (first.toNat / 4, (first.toNat + size - 1) / 4)
      if first ≥ 0 then words := List.range' low (high + 1 - low) ++ words
    if let some sp := known[2]?.join then
      if sp ≤ 0 then
        for (address, _) in line.calls do
          for word in (summary address).words do
            let place : Int := sp + 4 * (word : Int)
            if place ≥ 0 then words := place.toNat / 4 :: words
  return words.eraseDups.mergeSort

/-- The least stack that a function needs, if each function that it calls needs what `need` says. -/
def Followed.stack (f : Followed) (need : Nat → Nat) (strict : Bool) : Nat := Id.run do
  let isLost := strict && f.body.lines.any (·.ways.any fun | .lost _ => true | _ => false)
  let own := (lowest f.offsets).elim unknownStack fun low => if isLost then max low unknownStack else low
  let mut most := own
  for (line, known) in f.body.lines.zip f.offsets do
    let some known := known | continue
    let depth := (known[2]?.join).elim own fun sp => (-sp).toNat
    for (address, _) in line.calls do most := max most (depth + need address)
  return most

/--
What each function needs of the stack, in the order of `functions`. `outside` says it for the others. A function that
can call itself gets `unknownStack` where it does.
-/
def stacks (functions : List (Nat × Followed)) (outside : Nat → Nat) (strict : Bool) : Std.HashMap Nat Nat :=
    Id.run do
  let inside := Std.HashSet.ofList (functions.map (·.1))
  let mut known : Std.HashMap Nat Nat := {}
  let mut left := functions
  for _ in functions do
    let mut later := []
    let before := left.length
    for (address, f) in left do
      if f.body.lines.all (·.calls.all fun (a, _) => !inside.contains a || known.contains a) then
        known := known.insert address (f.stack (fun a => known[a]?.getD (outside a)) strict)
      else later := (address, f) :: later
    left := later.reverse
    if left.length == before then break
  let settled := known
  for (address, f) in left do
    let need (a : Nat) := settled[a]?.getD (if inside.contains a then unknownStack else outside a)
    known := known.insert address (f.stack need strict)
  return known

/-- The code of each function of a file, which is read when it is needed. The key is a section and an address. -/
abbrev Bodies := Std.HashMap (Nat × Nat) (Thunk (Parse Body))

def Places.bodies (p : Places) : Bodies :=
  p.at_.fold (init := {}) fun all (space, address) _ =>
    all.insert (space, address) (Thunk.mk fun _ => p.body space address)

def Bodies.read (bodies : Bodies) (space address : Nat) : Parse Body :=
  match bodies[(space, address)]? with
  | some body => body.get
  | none => throw "no function begins there"

/-- The functions at these addresses and all those that they can call, if their code can be read. -/
def Bodies.reached (bodies : Bodies) (space : Nat) (roots : List Nat) : List (Nat × Body) := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := roots
  let mut found := []
  for _ in [0:roots.length + bodies.size + 1] do
    if todo.isEmpty then break
    let mut next := []
    for address in todo do
      if seen.contains address then continue
      seen := seen.insert address
      if let .ok body := bodies.read space address then
        found := (address, body) :: found
        next := body.lines.foldl (fun next line => line.calls.map (·.1) ++ next) next
    todo := next
  return found

/--
Those of the functions that never return: no path from their first instruction does. A function whose code cannot be
read returns, and so do those at the addresses `back`, whatever their code shows.
-/
def neverReturn (functions : List (Nat × Body)) (back : List Nat := []) : Std.HashSet Nat := Id.run do
  -- at first none of them returns, and each round but the last finds one that does
  let mut never := Std.HashSet.ofList ((functions.map (·.1)).filter (!back.contains ·))
  for _ in [0:functions.length + 1] do
    let now := never
    for (address, body) in functions do
      if never.contains address && body.returns (!now.contains ·) then never := never.erase address
    if never.size == now.size then break
  return never

/-- A program, with the code of each function. -/
structure Program where
  places : Places
  /-- It says that it multiplies or divides. -/
  multiply : Bool
  bodies : Bodies

def Program.of (f : File) : Parse Program := do
  let places ← Places.of f
  return { places, multiply := ← attributesMultiply f.bytes, bodies := places.bodies }

/-- What is known about functions, and how much stack each needs. -/
structure Known where
  summary : Nat → Summary
  stack : Nat → Nat

/-- Describes functions, each followed up to the calls of those that never return. -/
def Known.of (functions : List (Nat × Body)) (never : Std.HashSet Nat) : Known := Id.run do
  let found := functions.map fun (address, body) => (address, body.follow never)
  -- a function whose code is known starts with nothing, and each round adds what it finds
  let mut all : Std.HashMap Nat Summary := Std.HashMap.ofList (found.map fun (a, _) => (a, {}))
  for _ in [0:200 * found.length + 1] do
    let mut changed := false
    for (address, f) in found do
      let now := all
      let summary (a : Nat) := now[a]?.getD .unknown
      let live := f.body.live f.offsets summary { mayRead := argumentRegs }
      let new : Summary := ⟨live[0]?.getD {}, f.words summary⟩
      if summary address != new then
        all := all.insert address new
        changed := true
    unless changed do break
  let summaries := all
  let needs := stacks found (fun _ => unknownStack) true
  return ⟨fun a => summaries[a]?.getD .unknown, fun a => needs[a]?.getD unknownStack⟩

/-! ## The claim -/

/-- One side of a claim with calls. -/
structure Side where
  /-- the compared function and those whose code is part of the claim, by address -/
  code : List (Nat × Body)
  /-- the functions that are only named, by address -/
  named : List (Nat × String)

/-- The name that both files give to the function at an address, and to no other one. -/
def sharedName (p other : Places) (space otherSpace address : Nat) : Option String :=
  let names := (p.at_[(space, address)]?.getD #[]).toList.map (·.name)
  (names.mergeSort (· ≤ ·)).find? fun name =>
    p.address space name == some address && (other.address otherSpace name).isSome

private def hex (address : Nat) : String := "0x" ++ (BitVec.ofNat 32 address).toHex

/-- Collects the code and the names for one side. -/
def Program.side (p : Program) (other : Places) (space otherSpace address : Nat) : Parse Side := do
  let mut code : List (Nat × Body) := []
  let mut named : List (Nat × String) := []
  let mut todo : List (Nat × Option Nat) := [(address, none)]
  for _ in [0:p.bodies.size + 1] do
    let mut next := []
    for (target, caller) in todo do
      if code.any (·.1 == target) || named.any (·.1 == target) then continue
      let shared := if caller.isNone then none else sharedName p.places other space otherSpace target
      if let some name := shared then
        named := named ++ [(target, name)]
        continue
      let body ← (p.bodies.read space target).mapError fun e => match caller with
        | some caller => s!"the call at {hex caller} leads to a function without a name of its own in both files, " ++
            s!"at {hex target}, and its code cannot be used: {e}"
        | none => e
      if let some (from_, to) := body.astray.head? then
        throw s!"the call at {hex from_} leads to {hex to}, where no function begins"
      code := code ++ [(target, body)]
      for line in body.lines do
        for (called, _) in line.calls do next := next ++ [(called, some line.address)]
    todo := next
    if todo.isEmpty then break
  return { code, named }

/--
The results that count for each function that the code of one side calls: those of `a0` and `a1` that are read
afterwards, or that the compared function returns. `returned` are its results.
-/
def results (code : List (Nat × Followed)) (known : Known) (returned : RegSet) : Std.HashMap Nat RegSet := Id.run do
  let lives := code.map fun (address, f) => (address, f.body, f.body.live f.offsets known.summary {})
  let mut wanted : Std.HashMap Nat RegSet := {}
  if let some (address, _) := code.head? then wanted := wanted.insert address returned
  for _ in [0:2 * code.length + 1] do
    let before := wanted
    for (address, body, live) in lives do
      for line in body.lines do
        for (called, back) in line.calls do
          let later := afterCall live back
          let counts := (later.read ||| later.mayRead ||| (later.returned &&& wanted[address]?.getD 0)) &&& resultRegs
          wanted := wanted.insert called (wanted[called]?.getD 0 ||| counts)
    if wanted.toList.all fun (a, set) => before[a]? == some set then break
  return wanted

/-- The arguments of a named function that are addresses in the stack of its caller at one of the calls. -/
def stackAddresses (code : List (Nat × Followed)) (address : Nat) : RegSet := Id.run do
  let mut found : RegSet := 0
  for (_, f) in code do
    for (line, known) in f.body.lines.zip f.offsets do
      if line.calls.any (·.1 == address) then
        for r in List.range' 10 8 do
          if (known.bind (·[r]?.join)).isSome then found := found ||| RegSet.of [r]
  return found

/-- Words of the stack of the caller as parts of memory. -/
def stackParts (words : List Nat) : List Calls.Memory :=
  words.eraseDups.mergeSort.map fun word => ⟨2#5, BitVec.ofNat 32 (4 * word), 4, .scratch⟩

/-- Builds the claim about functions with calls. `returned` are the registers in which the compared one returns. -/
def claimWithCalls (name : String) (a b : Program) (l r : Symbol) (left right : Side) (returned : RegSet) :
    Parse Calls.Claim := do
  let (spaceA, spaceB) := (a.places.file.space l, b.places.file.space r)
  let names := ((left.named ++ right.named).map (·.2)).eraseDups
  let named : List (String × Nat × Nat) := names.filterMap fun name => do
    return (name, ← a.places.address spaceA name, ← b.places.address spaceB name)
  let functionsA := a.bodies.reached spaceA (left.code.map (·.1) ++ named.map (·.2.1))
  let functionsB := b.bodies.reached spaceB (right.code.map (·.1) ++ named.map (·.2.2))
  let mut (neverA, neverB) := (neverReturn functionsA, neverReturn functionsB)
  -- a named function that returns in one of the files does so in the claim, so in the other file it counts as one too
  let mut back : List (Nat × Nat) := []
  for _ in named do
    let more := (named.map (·.2)).filter fun (x, y) => neverA.contains x != neverB.contains y
    if more.isEmpty then break
    back := back ++ more
    neverA := neverReturn functionsA (back.map (·.1))
    neverB := neverReturn functionsB (back.map (·.2))
  let never (x : Nat) := neverA.contains x
  let (knownA, knownB) := (Known.of functionsA neverA, Known.of functionsB neverB)
  let codeA := left.code.map fun (address, body) => (address, body.follow neverA)
  let codeB := right.code.map fun (address, body) => (address, body.follow neverB)
  let resultsA := results codeA knownA returned
  let resultsB := results codeB knownB returned
  let calls : List Calls.Function := named.map fun (name, x, y) =>
    let (one, two) := (knownA.summary x, knownB.summary y)
    let wanted := if never x then 0 else resultsA[x]?.getD 0 ||| resultsB[y]?.getD 0
    let anywhere := stackAddresses codeA x ||| stackAddresses codeB y
    let args := RegSet.without (one.live.read &&& two.live.read &&& argumentRegs) anywhere
    let may := (one.live.read ||| two.live.read ||| one.live.mayRead ||| two.live.mayRead |||
      ((one.live.returned ||| two.live.returned) &&& wanted)) &&& argumentRegs
    { name, left := BitVec.ofNat 32 x, right := BitVec.ofNat 32 y
      args := RegSet.regs args
      mayRead := RegSet.regs (RegSet.without may args)
      results := RegSet.regs wanted
      memory := stackParts (one.words ++ two.words)
      stack := max (knownA.stack x) (knownB.stack y)
      returns := !never x }
  let need (pick : Nat × Nat → Nat) (address : Nat) : Nat :=
    ((named.zip calls).find? fun ((_, place), _) => pick place == address).elim unknownStack (·.2.stack)
  let start (code : List (Nat × Followed)) (known : Known) (pick : Nat × Nat → Nat) : Live × List Nat × Nat :=
    match code with
    | [] => ({}, [], 0)
    | (address, f) :: _ =>
      ((f.body.live f.offsets known.summary {})[0]?.getD {}, f.words known.summary,
        (stacks code (need pick) false)[address]?.getD unknownStack)
  let (liveA, wordsA, stackA) := start codeA knownA (·.1)
  let (liveB, wordsB, stackB) := start codeB knownB (·.2)
  let live := liveA.or liveB
  -- only `a0` and `a1` are followed to the end; any other result can be what the caller put there
  let args := ((live.read ||| (live.returned &&& returned)) &&& argumentRegs) ||| RegSet.without returned resultRegs
  let claim : Calls.Claim := {
    function := {
      name, left := BitVec.ofNat 32 l.address, right := BitVec.ofNat 32 r.address
      args := RegSet.regs args
      mayRead := RegSet.regs (RegSet.without (live.mayRead &&& argumentRegs) args)
      results := RegSet.regs returned
      memory := stackParts (wordsA ++ wordsB)
      stack := max stackA stackB }
    left := left.code.flatMap (·.2.pieces)
    right := right.code.flatMap (·.2.pieces)
    calls }
  (ClaimFile.fits (a.places.file.compressed || b.places.file.compressed) claim).mapError
    fun e => s!"a claim about these calls would not be valid: {e}"
  return claim

/-- The only function of a file with this name. -/
def Program.symbol (p : Program) (name : String) : Parse Symbol := do
  let found := (← p.places.file.symbols 2).filter (·.name == name)
  if found.size > 1 then throw s!"more than one function named {name}"
  let some first := found[0]? | throw s!"no function named {name}"
  return first

/-- If the code gets to another function, or to its own cold part. -/
def Body.leaves (body : Body) : Bool :=
  body.pieces.length > 1 || !body.astray.isEmpty || body.lines.any (!·.calls.isEmpty)

/-- A claim about two functions. -/
inductive Made
  /-- about code without calls, as the text of a claim file -/
  | plain (text : String)
  | calls (processor : String) (claim : Calls.Claim)

/-- The text of the claim file. A renderer only sees the code, and the processor is that of the files. -/
def Made.text : Made → Parse String
  | .plain text => return text
  | .calls processor claim => do
    let j ← Lean.Json.parse (ClaimFile.renderCalls claim)
    return (j.setObjVal! "processor" processor).pretty ++ "\n"

/-- A claim about code without calls. -/
def claimWithoutCalls (left right : List Encoded) : List (String × Lean.Json) :=
  -- the larger frame of the two sides; none if `sp` of one side cannot be followed
  let size := (do return max (← frame left) (← frame right) : Option Nat).getD 0
  let stack := if size == 0 then [] else
    [("assume", Lean.Json.arr #[Lean.Json.mkObj [("register", "sp"), ("multipleOf", Lean.toJson (16 : Nat))]]),
     ("memory", Lean.Json.arr #[Lean.Json.mkObj [("name", "stack"), ("at", "sp"),
       ("offset", Lean.toJson (-(size : Int))), ("bytes", Lean.toJson size), ("access", "scratch")]])]
  [("format", Lean.toJson (if size == 0 then 1 else 2 : Nat)),
    ("left", Lean.toJson (left.map RV32.Encoded.toHex)), ("right", Lean.toJson (right.map RV32.Encoded.toHex)),
    ("mayDiffer", Lean.toJson #["a1-a7", "t0-t6"])] ++ stack

/--
The claim about the function with this name in two programs. An error about one of them begins with the path of its file.
If the function calls others, `returned` are the registers in which it returns something.
-/
def claimOf (left right : System.FilePath) (a b : Program) (name : String) (returned : RegSet := RegSet.of [10]) :
    Parse Made := do
  let inFile {α : Type} (path : System.FilePath) (x : Parse α) : Parse α := x.mapError (s!"{path}: " ++ ·)
  let l ← inFile left (a.symbol name)
  let r ← inFile right (b.symbol name)
  let codeA ← inFile left (a.places.file.code l)
  let codeB ← inFile right (b.places.file.code r)
  let bodyA ← inFile left (a.bodies.read (a.places.file.space l) l.address)
  let bodyB ← inFile right (b.bodies.read (b.places.file.space r) r.address)
  let processor := "rv32i" ++ (if a.multiply || b.multiply then "m" else "") ++
    (if a.places.file.compressed || b.places.file.compressed then "c" else "")
  if bodyA.leaves || bodyB.leaves then
    let sideA ← inFile left (a.side b.places (a.places.file.space l) (b.places.file.space r) l.address)
    let sideB ← inFile right (b.side a.places (b.places.file.space r) (a.places.file.space l) r.address)
    return .calls processor (← claimWithCalls name a b l r sideA sideB returned)
  return .plain <| (Lean.Json.mkObj (("processor", processor) :: claimWithoutCalls codeA codeB)).pretty ++ "\n"

/-- Reads two files and writes the claim about the function with this name. -/
def claim (left right : System.FilePath) (name : String) : IO String := do
  let read (path : System.FilePath) : IO Program := do
    let bytes ← IO.FS.readBinFile path
    IO.ofExcept <| (File.read bytes >>= Program.of).mapError fun e => IO.userError s!"{path}: {e}"
  IO.ofExcept <| (claimOf left right (← read left) (← read right) name >>= Made.text).mapError IO.userError

end Matchmark.Elf
