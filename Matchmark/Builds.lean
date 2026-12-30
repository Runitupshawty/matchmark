/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.ElfClaim
import Matchmark.Certificate
import Matchmark.Show

/-!
Compares functions in ELF files; no verdict rests on this list. A `Report` is what was found, and text,
JSON and Markdown are all written from it.
-/
set_option autoImplicit false
namespace Matchmark.Builds

open Lean (Json toJson)
open Matchmark.Show (printable)

/-- What the list says about the functions with one name. -/
inductive State
  | onlyOld
  | onlyNew
  /-- The same instructions, and calls of the same functions. -/
  | same
  /-- Equal instructions whose meaning may depend on where the function lies. -/
  | uncovered (reason : String)
  | changed
  | duplicate
  | unreadable (reason : String)
  /-- Rarely used code that the compiler split off from this function. It counts as code of the function. -/
  | part (function : String)
  deriving BEq, Repr

/-- Where two functions lead outside of them. -/
inductive Outside
  /-- to the same function in both files -/
  | same
  /-- to functions that have no name in common -/
  | other
  /-- to a place where no function begins, in one of the files -/
  | nowhere

/-- An instruction that leads somewhere: what it is without its distance, `none` for a call, and the distance. -/
private def leading (i : RV32.Encoded) : Option (Option RV32.Instr × RV32.Word) :=
  match i.decode, Calls.callOffset i with
  | some (.branch c a b offset), _ => some (some (.branch c a b 0), offset)
  | some (.jump offset), _ => some (some (.jump 0), offset)
  | none, some offset => some (none, offset)
  | _, _ => none

/--
Compares the code of a function in two files. Two calls or jumps that lead to the same function are the same, also
over another distance. `outside` says where two of them lead that go this many bytes from the first instruction, and
`never` if a call that leads there never comes back, in both files.
-/
def state (old new : List RV32.Encoded) (outside : RV32.Word → RV32.Word → Outside := fun _ _ => .nowhere)
    (never : RV32.Word → RV32.Word → Bool := fun _ _ => false) : State := Id.run do
  if old.length != new.length then return .changed
  let mut uncovered := none
  let mut start := 0#32
  let mut goesOn := true
  for ((x, y), index) in (old.zip new).zipIdx do
    let text := s!"instruction {index + 1}, {x.toHex}"
    if x.size != y.size then return .changed
    goesOn := !(x.decode matches some .ret | some (.jump _))
    match leading x, leading y with
    | some (kind, far), some (kind', far') =>
      if kind != kind' then return .changed
      let isInside := kind.isSome && ((RV32.target old index far).isSome || (RV32.target new index far').isSome)
      match if isInside then .nowhere else outside (start + far) (start + far') with
      | .same => if kind.isNone && never (start + far) (start + far') then goesOn := false
      | .other => return .changed
      | .nowhere =>
        if x != y then return .changed
        unless isInside do uncovered := uncovered <|> some s!"{text}, leads out of the function"
    | _, _ =>
      if x != y then return .changed
      if x.decode.isNone then uncovered := uncovered <|> some s!"the model does not cover {text}"
    start := start + BitVec.ofNat 32 x.size
  if goesOn then uncovered := uncovered <|> some "the code runs on past its last instruction"
  return uncovered.elim .same .uncovered

/-- Groups symbols under their names. -/
private def byName (symbols : Array Elf.Symbol) : Std.HashMap String (Array Elf.Symbol) := Id.run do
  let mut result := {}
  for symbol in symbols do
    result := result.insert symbol.name ((result[symbol.name]?.getD #[]).push symbol)
  return result

/--
Where two functions lead that go this many bytes from their first instructions. Only a function that the list has a
line about can be the same one: about any other nobody would hear that its code differs. `inside` are functions with the
same code. The same place in the middle of one of them is the same too: the cold part of a function jumps back like that.
-/
private def leadTo (old new : Elf.Places) (isListed : String → Bool) (inside : List (Elf.Symbol × Elf.Symbol))
    (l r : Elf.Symbol) (far far' : RV32.Word) : Outside :=
  let (spaceL, spaceR) := (old.file.space l, new.file.space r)
  let (x, y) := (Elf.away l.address far, Elf.away r.address far')
  match old.at_[(spaceL, x)]?, new.at_[(spaceR, y)]? with
  | some there, some there' =>
    match Elf.sharedName old new spaceL spaceR x with
    | some name => if new.address spaceR name != some y then .other else if isListed name then .same else .nowhere
    | none => if there.any fun s => there'.any (·.name == s.name) then .nowhere else .other
  | none, none =>
    if inside.any fun (a, b) => old.file.space a == spaceL && new.file.space b == spaceR &&
        a.address ≤ x && x < a.address + a.size && x - a.address + b.address == y then .same else .nowhere
  | _, _ => .nowhere

/--
The functions of a file that never return, of those that a function ends with a call of. Each has the section and the
address where it begins.
-/
private def neverReturn (places : Elf.Places) (functions : Array Elf.Symbol) : Std.HashSet (Nat × Nat) := Id.run do
  let mut last : Std.HashMap Nat (List Nat) := {}
  for symbol in functions do
    let .ok code := places.file.code symbol | continue
    let some far := code.getLast?.bind Calls.callOffset | continue
    let before := (code.dropLast.map (·.size)).sum
    last := last.alter (places.file.space symbol) fun found =>
      some (Elf.away (symbol.address + before) far :: found.getD [])
  let bodies := places.bodies
  return last.fold (init := {}) fun all space roots =>
    (Elf.neverReturn (bodies.reached space roots)).fold (init := all) fun all address => all.insert (space, address)

/-- What the list says about a function, given what the comparison of one of its parts says. -/
private def State.withPart (state : State) (name : String) : State → State
  | .changed | .onlyOld | .onlyNew => if state matches .same | .uncovered _ then .changed else state
  | .uncovered reason => if state == .same then .uncovered s!"{name}: {reason}" else state
  | _ => state

/-- Compares each function name from two files. A part that the compiler split off counts for its function. -/
def functions (old new : Elf.File) : Elf.Parse (List (String × State)) := do
  let oldPlaces ← Elf.Places.of old
  let newPlaces ← Elf.Places.of new
  let left ← old.symbols 2
  let right ← new.symbols 2
  if left.isEmpty || right.isEmpty then throw "no function symbols; the program may be stripped"
  let lm := byName left
  let rm := byName right
  let names := ((lm.toList.map Prod.fst) ++
    (rm.toList.filter (fun (name, _) => !lm.contains name)).map Prod.fst).mergeSort (· ≤ ·)
  let (neverOld, neverNew) := (neverReturn oldPlaces left, neverReturn newPlaces right)
  let isListed (name : String) := lm.contains name && rm.contains name
  let compare (inside : List (Elf.Symbol × Elf.Symbol)) (name : String) : State :=
    let ls := lm[name]?.getD #[]
    let rs := rm[name]?.getD #[]
    if ls.size > 1 || rs.size > 1 then .duplicate
    else match ls[0]?, rs[0]? with
      | none, _ => .onlyNew
      | _, none => .onlyOld
      | some l, some r => match old.code l, new.code r with
        | .error e, _ => .unreadable s!"old: {e}"
        | _, .error e => .unreadable s!"new: {e}"
        | .ok a, .ok b => Builds.state a b (leadTo oldPlaces newPlaces isListed inside l r) fun far far' =>
            neverOld.contains (old.space l, Elf.away l.address far) &&
              neverNew.contains (new.space r, Elf.away r.address far')
  let first := names.map fun name => (name, compare [] name)
  let same := first.filterMap fun (name, state) => do
    guard (state == .same)
    return (← (lm[name]?.getD #[])[0]?, ← (rm[name]?.getD #[])[0]?)
  let states : List (String × State) := first.map fun (name, state) => (name, if state == .same then state else compare same name)
  let ownersL ← oldPlaces.partOf
  let ownersR ← newPlaces.partOf
  -- the function has to be the same one in each file that has the part
  let owner (name : String) : Option String := match lm.contains name, rm.contains name with
    | true, true => if ownersL[name]? == ownersR[name]? then ownersL[name]? else none
    | true, false => ownersL[name]?
    | _, _ => ownersR[name]?
  let parts := states.filterMap fun (name, state) => do
    guard (state != .duplicate)
    return (← owner name, name, state)
  return states.map fun (name, state) => (name,
    match parts.find? (·.2.1 == name) with
    | some (function, _) => .part function
    | none => (parts.filter (·.1 == name)).foldl (fun state (_, part, its) => state.withPart part its) state)

/-- A loaded section, including its location, permissions and file contents. -/
private structure DataSection where
  name : String
  flags : Nat
  address : Nat
  size : Nat
  bytes : Array UInt8
  deriving BEq, Repr

/-- A defined variable and the section containing it. -/
private structure Variable where
  name : String
  «section» : String
  address : Nat
  size : Nat
  deriving BEq, Repr

/-- Reads loaded data sections, refusing bytes that still need relocation. -/
private def dataSections (f : Elf.File) : Elf.Parse (Except String (List DataSection)) := do
  let mut result := []
  for (s, idx) in f.sections.toList.zipIdx do
    if s.flags / 2 % 2 == 1 && s.flags / 4 % 2 == 0 && s.size > 0 then
      let name ← f.sectionName s
      if !f.linked && f.sections.any (fun r => (r.kind == 4 || r.kind == 9) && r.info == idx) then
        return .error s!"the linker still changes {name}"
      let bytes ← if s.kind == 8 then pure ByteArray.empty else do
        Elf.bounded f.bytes s.offset s.size
        pure (f.bytes.extract s.offset (s.offset + s.size))
      result := ⟨name, s.flags, s.addr, s.size, bytes.data⟩ :: result
  return .ok result

/--
Reads the loaded code sections, and says if one of them has a byte other than zero that belongs to no
function symbol: code that no line of the list is about. Refuses such code if the linker still changes it.
-/
private def codeSections (f : Elf.File) : Elf.Parse (Except String (List DataSection × Bool)) := do
  let symbols ← f.symbols 2
  let mut result := []
  let mut other := false
  for (s, idx) in f.sections.toList.zipIdx do
    if s.flags / 2 % 2 == 1 && s.flags / 4 % 2 == 1 && s.size > 0 then
      let name ← f.sectionName s
      let bytes ← if s.kind == 8 then pure #[] else do
        Elf.bounded f.bytes s.offset s.size
        pure (f.bytes.extract s.offset (s.offset + s.size)).data
      let base := if f.linked then s.addr else 0
      let mut inside := Array.replicate bytes.size false
      for symbol in symbols do
        if symbol.«section» == idx && symbol.address ≥ base then
          let start := symbol.address - base
          for i in [start:min (start + symbol.size) bytes.size] do
            inside := inside.set! i true
      if (bytes.zip inside).any (fun (byte, covered) => byte != 0 && !covered) then other := true
      unless f.linked do
        for r in f.sections do
          if (r.kind == 4 || r.kind == 9) && r.info == idx then
            unless r.entry ≥ 8 && r.size % r.entry == 0 do throw "invalid relocation table"
            for j in [0:r.size / r.entry] do
              unless inside[← Elf.number f.bytes (r.offset + j * r.entry) 4]?.getD false do
                return .error s!"the linker still changes {name}"
      result := ⟨name, s.flags, s.addr, s.size, bytes⟩ :: result
  return .ok (result, other)

/-- The names under which two files do not have the same sections. -/
private def changedSections (a b : List DataSection) : List String :=
  let names := ((a ++ b).map (·.name)).eraseDups.mergeSort (· ≤ ·)
  names.filter fun name =>
    let sort (xs : List DataSection) := xs.mergeSort (fun x y => reprStr x ≤ reprStr y)
    sort (a.filter (·.name == name)) != sort (b.filter (·.name == name))

/-- Says what differs outside the functions and the data: other code and the entry address. -/
def outside (old new : Elf.File) : Elf.Parse (List String) := do
  let code := match ← codeSections old, ← codeSections new with
    | .ok (a, inOld), .ok (b, inNew) =>
      let names := changedSections a b
      if !(inOld || inNew) || names.isEmpty then []
      else ["there is code outside the functions, and these sections differ: " ++
        String.intercalate ", " names]
    | .error e, _ | _, .error e => ["code outside the functions not compared: " ++ e]
  -- the entry address is at byte 24 of the header
  let entry := if (← Elf.number old.bytes 24 4) == (← Elf.number new.bytes 24 4) then []
    else ["entry address differs"]
  return code ++ entry

/-- Reads defined variables with the names of their sections. -/
private def variables (f : Elf.File) : Elf.Parse (List Variable) := do
  let mut result := []
  for s in (← f.symbols 1) do
    let name ← if s.«section» ≥ 0xff00 then pure (toString s.«section») else do
      let some sec := f.sections[s.«section»]? | throw "invalid variable section"
      f.sectionName sec
    result := ⟨s.name, name, s.address, s.size⟩ :: result
  return result

/-- Lists changed data section names and records changed variables. -/
def data (old new : Elf.File) : Elf.Parse (Except String (List String)) := do
  let left ← dataSections old
  let right ← dataSections new
  let (.ok a, .ok b) := (left, right) | return .error <| match left, right with
    | .error e, _ => e
    | _, .error e => e
    | _, _ => "data cannot be compared"
  let changed := changedSections a b
  let x ← variables old
  let y ← variables new
  let sortVars (xs : List Variable) := xs.mergeSort (fun x y => reprStr x ≤ reprStr y)
  return .ok (if sortVars x == sortVars y then changed else changed ++ ["variables"])

/-- A comparison of function instructions, loaded data and what lies outside both. -/
structure Comparison where
  functions : List (String × State)
  data : Except String (List String)
  /-- One line for each difference outside the functions and the data. -/
  outside : List String

/-- Compares the functions, the data and the rest of two ELF files. -/
def compare (old new : ByteArray) : Elf.Parse Comparison := do
  let a ← Elf.File.read old
  let b ← Elf.File.read new
  return ⟨← functions a b, ← data a b, ← outside a b⟩

/-- Returns zero only for identical covered functions, identical data and no difference outside them. -/
def Comparison.code (c : Comparison) : UInt32 :=
  if c.functions.all (fun (_, state) => state matches .same | .part _) &&
      (match c.data with | .ok [] => true | _ => false) && c.outside.isEmpty then 0 else 2

/-- The category of a function, in the words of every format. -/
def State.label : State → String
  | .onlyOld => "only in old"
  | .onlyNew => "only in new"
  | .same => "same code"
  | .uncovered _ => "same words but not covered"
  | .changed => "changed"
  | .duplicate => "duplicate"
  | .unreadable _ => "unreadable"
  | .part _ => "part of a function"

/-- Why a function is in its category, if there is more to say. -/
def State.reason : State → Option String
  | .uncovered reason | .unreadable reason => some reason
  | .part function => some s!"belongs to {function}"
  | _ => none

/-- What was found out about the functions with one name. -/
structure Row where
  name : String
  state : State
  /-- For a changed function for which claims were asked for: the word of its answer, or `no claim`. -/
  answer : Option String := none
  /-- The claim file, if one was written. -/
  claim : Option String := none
  /-- What the answer says beyond its word. -/
  details : List String := []

/-- What the line about a function starts with in text, and the heading it stands under in Markdown. -/
def Row.label (r : Row) : String := r.answer.elim r.state.label ("changed, " ++ ·)

/-- What a line says after the label: the name and what belongs to it, then the lines below it. -/
def Row.entry (r : Row) : String × List String :=
  match r.answer, r.claim with
  | none, _ => (r.name ++ r.state.reason.elim "" (": " ++ ·), [])
  | some _, none => (r.name ++ ": " ++ "\n".intercalate r.details, [])
  | some _, some path => (r.name ++ "  (" ++ path ++ ")", r.details.map ("    " ++ ·))

/-- The lines about one function in text. -/
def Row.lines (r : Row) : List String :=
  let (first, below) := r.entry
  let padding := String.ofList (List.replicate (28 - r.label.length) ' ')
  printable (r.label ++ padding ++ first) :: below

/-- Formats one function in the listing. -/
def functionLine (name : String) (state : State) : String :=
  "\n".intercalate ({ name, state : Row }).lines

/-- Everything that a comparison of two builds says. -/
structure Report where
  rows : List Row
  data : Except String (List String)
  /-- One line for each difference outside the functions and the data. -/
  outside : List String
  code : UInt32

/-- The lines in text about everything that is not a function. -/
def Report.rest (r : Report) : List String :=
  let dataLine := match r.data with
    | .ok [] => "data is the same"
    | .ok names => "data differs: " ++ String.intercalate ", " names
    | .error reason => "data not compared: " ++ reason
  (dataLine :: r.outside).map printable

/-- Formats a report for a person. -/
def Report.text (r : Report) : String :=
  String.intercalate "\n" (r.rows.flatMap Row.lines ++ r.rest) ++ "\n"

/-- Formats a report for a program. Names stand in it as the files give them. -/
def Report.json (r : Report) : String :=
  let row (f : Row) := Json.mkObj <|
    [("name", toJson f.name), ("category", toJson f.state.label)] ++
    f.state.reason.toList.map (fun reason => ("reason", toJson reason)) ++
    f.answer.toList.map (fun word => ("answer", toJson word)) ++
    f.claim.toList.map (fun path => ("claim", toJson path)) ++
    (if f.details.isEmpty then [] else [("details", toJson f.details)])
  let data := match r.data with
    | .ok names => Json.mkObj [("differing", toJson names)]
    | .error reason => Json.mkObj [("notCompared", toJson reason)]
  (Json.mkObj [("exitCode", toJson r.code.toNat), ("functions", Json.arr (r.rows.map row).toArray),
    ("data", data), ("outside", toJson r.outside)]).compress ++ "\n"

/--
Formats a report as Markdown. Outside the blocks of code stand only words of Matchmark's own and numbers;
everything that comes from a file, above all the names, stands inside one.
-/
def Report.markdown (r : Report) : String :=
  let labels := (r.rows.map Row.label).eraseDups
  let under (label : String) := r.rows.filter (·.label == label)
  let counts := Show.table ["Category", "Functions"] <|
    labels.map fun label => [label, toString (under label).length]
  let groups := labels.flatMap fun label =>
    let lines := (under label).flatMap fun f => f.entry.1 :: f.entry.2
    [s!"### {label}", Show.fenced ("\n".intercalate (lines.map printable))]
  "\n\n".intercalate (["## Matchmark: two builds", s!"Exit code: {r.code}", counts] ++ groups ++
    ["### data and other code", Show.fenced ("\n".intercalate r.rest)]) ++ "\n"

/-- What is left to print. `streamed` says that the text was printed line by line while it was made. -/
def Report.output (r : Report) (json markdown streamed : Bool) : String :=
  if json then r.json else if markdown then r.markdown else if streamed then "" else r.text

/-- Gives each function a distinct portable claim filename. -/
def fileNames (names : List String) : List String := Id.run do
  let mut used : List String := []
  let mut result := []
  for name in names do
    let chars := name.toList.take 100 |>.map fun c =>
      if c.isAlphanum && c.toNat < 128 || c == '_' || c == '-' || c == '.' then c else '_'
    let chars := match chars with
      | '.' :: rest => '_' :: rest
      | [] => ['_']
      | _ => chars
    let mut base := String.ofList chars
    let device := (base.splitOn ".").head!.toLower
    if ["con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7",
        "com8", "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8",
        "lpt9"].contains device then base := "_" ++ base
    let mut candidate := base ++ ".json"
    for i in [2:names.length + 3] do
      if used.contains candidate.toLower then candidate := base ++ "-" ++ toString i ++ ".json"
    used := candidate.toLower :: used
    result := candidate :: result
  return result.reverse

/-- The answer for a changed function. -/
inductive Answer
  | equivalent | different | unknown | error | noClaim
  deriving BEq, Repr

/-- Combines answers with the parts of a comparison that have no answer. -/
def exitCode (c : Comparison) (answers : List (String × Answer)) : UInt32 :=
  if answers.any (fun (_, a) => a == .different) then 1
  else if answers.any (fun (_, a) => a == .error) then 3
  else if c.functions.all (fun (name, state) => (state matches .same | .part _) ||
      (state == .changed && answers.any (fun (n, a) => n == name && a == .equivalent))) &&
      (match c.data with | .ok [] => true | _ => false) && c.outside.isEmpty then 0 else 2

/-- The report about a comparison for which no claims were asked for. -/
def Comparison.report (c : Comparison) : Report :=
  { rows := c.functions.map fun (name, state) => { name, state }
    data := c.data, outside := c.outside, code := c.code }

/-- Formats a comparison for a person. -/
def Comparison.text (c : Comparison) : String := c.report.text

/-- Compares two files, and gives them back; an error about a file that cannot be read names it. -/
private def load (old new : System.FilePath) : IO (Comparison × Elf.File × Elf.File) := do
  let read (path : System.FilePath) := do
    let bytes ← IO.FS.readBinFile path
    let file ← IO.ofExcept <| (Elf.File.read bytes).mapError fun e => IO.userError s!"{path}: {e}"
    return file
  let a ← read old
  let b ← read new
  let fs ← IO.ofExcept <| functions a b |>.mapError IO.userError
  let ds ← IO.ofExcept <| data a b |>.mapError IO.userError
  let rest ← IO.ofExcept <| outside a b |>.mapError IO.userError
  return (⟨fs, ds, rest⟩, a, b)

/-- Reads two files and reports on them without comparing any code. -/
def list (old new : System.FilePath) : IO Report := do
  return (← load old new).1.report

/-- The fields that a rules file gives for claims, as written. -/
private structure Fields where
  mayDiffer : Option Json := none
  assume : Option Json := none
  memory : Option Json := none
  addMemory : Option Json := none

/-- A field of a function replaces that of `all`. -/
private def Fields.over (own all : Fields) : Fields :=
  ⟨own.mayDiffer <|> all.mayDiffer, own.assume <|> all.assume, own.memory <|> all.memory,
    own.addMemory <|> all.addMemory⟩

/-- The parts of memory of a field as they are written, with their names. A part of the rules cannot hold numbers. -/
private def named (key : String) (value : Option Json) : Except String (List (String × Json)) := do
  let some j := value | return []
  let read (item : Json) : Except String (String × Json) := do
    let (name, _, holds) ← ClaimFile.memoryPart item
    if holds.isSome then throw "rules do not take `holds`"
    return (name, item)
  ClaimFile.within key (ClaimFile.list read j)

private def Fields.added (f : Fields) : Except String (List (String × Json)) := named "addMemory" f.addMemory

/--
Reads the fields as the parser of claim files does, with the parts of `addMemory` after those of `memory`.
The stack frame is not among them: `apart` conditions name parts of the rules only.
-/
private def Fields.parts (f : Fields) : Except String ClaimFile.Parts := do
  let replaced ← named "memory" f.memory
  let added ← f.added
  let mut memory := f.memory
  unless added.isEmpty do
    for ((name, _), i) in added.zipIdx do
      if (replaced ++ added.take i).any (·.1 == name) then
        throw s!"addMemory: entry {i + 1}: part name '{name}' is used twice"
    memory := some (.arr ((replaced ++ added).map Prod.snd).toArray)
  let given := [("mayDiffer", f.mayDiffer), ("assume", f.assume), ("memory", memory)].filterMap
    fun (key, value) => value.map (key, ·)
  ClaimFile.parts (Json.mkObj ([("left", Json.arr #[]), ("right", Json.arr #[])] ++ given)) 2

private def fields (j : Json) : Except String Fields := do
  let get ← ClaimFile.object ["mayDiffer", "assume", "memory", "addMemory"] j
  return ⟨get "mayDiffer", get "assume", get "memory", get "addMemory"⟩

/-- The rules for claims: those for all functions, and for each named function those that hold for it. -/
structure Rules where
  private all : Fields := {}
  private functions : List (String × Fields) := []

/--
Reads rules. `all` has to be valid by itself, and the rules of a function together with the fields that it
takes from `all`. Every name has to be one of `names`.
-/
private def Rules.parse (names : List String) (j : Json) : Except String Rules := do
  let get ← ClaimFile.object ["all", "functions"] j
  let all ← match get "all" with
    | none => pure {}
    | some j => ClaimFile.within "all" do
      let all ← fields j
      discard all.parts
      pure all
  let entries ← match get "functions" with
    | none => pure []
    | some (.obj entries) => pure entries.toList
    | some _ => throw "functions: an object is needed here"
  let functions ← entries.mapM fun (name, j) => ClaimFile.within "functions" <| ClaimFile.within name do
    unless names.contains name do throw "neither program has a function of this name"
    let own ← fields j
    let merged := own.over all
    match merged.parts with
    | .ok _ => pure (name, merged)
    | .error e =>
      -- `all` is valid, so a condition of it can only fail with the memory of this function
      throw <| if own.assume.isNone && e.startsWith "assume:" then s!"with `assume` of `all`: {e}" else e
  return { all, functions }

/-- Reads a rules file. An error names the file and the place in it. -/
private def Rules.load (path : System.FilePath) (names : List String) : IO Rules := do
  let source ← try IO.FS.readFile path
    catch e => throw <| IO.userError s!"{path}: {e}"
  IO.ofExcept <| ClaimFile.within path.toString do
    let j ← ClaimFile.within "this is not valid JSON" (Json.parse source)
    Rules.parse names j

/--
Puts the rules for a function into its default claim. The processor and the code stay as they are, and so
does every field for which there is no rule; the others are written as the renderer of claim files does.

If `addMemory` leaves the stack frame in the claim, its condition on `sp` stays as well. The frame is memory
that nothing else uses, so each part behind a register other than `sp` is also `apart` from it.
-/
private def Fields.apply (f : Fields) (claim : String) : Except String String := do
  let adds := !(← f.added).isEmpty
  if f.mayDiffer.isNone && f.assume.isNone && f.memory.isNone && !adds then return claim
  let mut result ← Json.parse claim
  let standard ← ClaimFile.parts result 2
  let parts ← f.parts
  let frame := if adds && f.memory.isNone then standard.memory else []
  -- without the frame, only the conditions of the rules are written
  let mut assume := parts.assume
  unless frame.isEmpty do
    if f.assume.isNone then assume := standard.assume
    let ofFrame := standard.assume ++
      frame.flatMap fun stack => (parts.memory.filter (·.reg != 2#5)).map (.apart stack)
    assume := assume ++ ofFrame.filter (!assume.contains ·)
  let written ← Json.parse <| ClaimFile.render
    { left := [], right := [], assume, mayDiffer := parts.mayDiffer, memory := frame ++ parts.memory }
  let keys := (if f.mayDiffer.isSome then ["mayDiffer"] else []) ++
    (if f.assume.isSome || !frame.isEmpty then ["assume"] else []) ++
    (if f.memory.isSome || adds then ["memory"] else [])
  for key in keys do
    result := match written.getObjVal? key, result with
      | .ok value, _ => result.setObjVal! key value
      -- the renderer leaves out `memory` if there are no parts, and the default claim may name a stack frame
      | .error _, .obj fields => .obj (fields.erase key)
      | .error _, other => other
  -- only format 2 has memory, `multipleOf`, `signed` and `apart`
  let secondFormat := (result.getObjVal? "memory").isOk ||
    assume.any (fun | .multipleOf .. | .signed .. | .apart .. => true | _ => false) ||
    (f.assume.isNone && (result.getObjVal? "assume").isOk)
  result := result.setObjVal! "format" (toJson (if secondFormat then 2 else 1 : Nat))
  return result.pretty ++ "\n"

/--
The registers in which a function that calls others returns something: those that a call can change and that the rules
do not let differ.
-/
private def Fields.returned (f : Fields) : Except String Elf.RegSet := do
  if f.mayDiffer.isNone then return Elf.RegSet.of [10]
  let differ := Elf.RegSet.of ((← f.parts).mayDiffer.map (·.toNat))
  return Elf.changedByCalls.without (differ ||| Elf.RegSet.of [1])

/--
Puts the rules for a function that calls others into its claim. Its frame is a part of `stack`, so `memory` only takes
the place of the arguments on the stack. What `mayDiffer` says is in the claim already, as its results.
-/
private def Fields.applyWithCalls (f : Fields) (claim : Calls.Claim) : Except String Calls.Claim := do
  let parts ← f.parts
  if let some reg := parts.mayDiffer.find? fun r => f.mayDiffer.isSome && r != 0#5 && !Elf.changedByCalls.has r.toNat then
    throw s!"the rules let {ClaimFile.regName reg} differ, and a function that calls others has to keep it"
  let use : Access → Calls.Use | .read => .read | .write => .write | .scratch => .scratch
  -- a condition only says where a part is
  let place (p : Part) : Part := { p with access := .read }
  return { claim with function := { claim.function with
    memory := (if f.memory.isSome then [] else claim.function.memory) ++
      parts.memory.map fun p => ⟨p.reg, p.offset, p.size, use p.access⟩
    assume := parts.assume.map fun | .apart a b => .apart (place a) (place b) | cond => cond } }

/-- The claim about a changed function, with its rules. -/
private def Rules.claim (rules : Rules) (old new : System.FilePath) (a b : Elf.Program) (name : String) :
    Except String String := do
  let f := (rules.functions.lookup name).getD rules.all
  match ← Elf.claimOf old new a b name (← f.returned) with
  | .plain text => f.apply text
  | .calls processor claim => (Elf.Made.calls processor (← f.applyWithCalls claim)).text

/-- Creates a file only if it does not exist. -/
private def writeNew (path : System.FilePath) (contents : String) : IO Unit := do
  let handle ← IO.FS.Handle.mk path .writeNew
  handle.putStr contents
  handle.flush

/-- Writes claims and reports each answer in function order, saying each line of text as it is known. -/
def answer (old new dir : System.FilePath) (ask : System.FilePath → IO (String × List String))
    (say : String → IO Unit) (rulesFile : Option System.FilePath := none) : IO Report := do
  let (c, oldFile, newFile) ← load old new
  let oldProgram ← IO.ofExcept <| (Elf.Program.of oldFile).mapError fun e => IO.userError s!"{old}: {e}"
  let newProgram ← IO.ofExcept <| (Elf.Program.of newFile).mapError fun e => IO.userError s!"{new}: {e}"
  let rules ← match rulesFile with
    | none => pure {}
    | some path => Rules.load path (c.functions.map Prod.fst)
  try
    Certificate.checkFree dir
    IO.FS.createDirAll dir
    let probe := dir / ".matchmark-write-test"
    writeNew probe ""
    IO.FS.removeFile probe
  catch e => throw <| IO.userError s!"{dir}: {e}"
  let files := fileNames (c.functions.map Prod.fst)
  let mut answers := []
  let mut rows := []
  for ((name, state), file) in c.functions.zip files do
    let mut row : Row := { name, state }
    if state == .changed then
      match rules.claim old new oldProgram newProgram name with
      | .error e =>
        row := { row with answer := some "no claim", details := [e] }
        answers := (name, .noClaim) :: answers
      | .ok contents =>
        let path := dir / file
        try writeNew path contents
        catch e => throw <| IO.userError s!"{dir}: {e}"
        let (word, details) ← ask path
        let result := match word with
          | "equivalent" => Answer.equivalent
          | "different" => Answer.different
          | "unknown" => Answer.unknown
          | _ => Answer.error
        row := { row with
          answer := some word
          claim := some path.toString
          details := if result == .equivalent then [] else details.flatMap (·.splitOn "\n") }
        answers := (name, result) :: answers
    for line in row.lines do say line
    rows := row :: rows
  let report : Report :=
    { rows := rows.reverse, data := c.data, outside := c.outside, code := exitCode c answers }
  for line in report.rest do say line
  return report

end Matchmark.Builds
