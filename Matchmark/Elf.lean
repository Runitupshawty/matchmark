/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Lean
import Matchmark.Trusted.ClaimFile

/-! Reading function code from 32-bit little-endian RISC-V ELF files. -/
set_option autoImplicit false
namespace Matchmark.Elf

abbrev Parse := Except String

def number (b : ByteArray) (pos len : Nat) : Parse Nat := do
  unless pos ≤ b.size && len ≤ b.size - pos do throw "truncated ELF file"
  let mut n := 0
  for i in [0:len] do
    let some byte := b[pos + i]? | throw "truncated ELF file"
    n := n + byte.toNat * 256 ^ i
  return n

def bounded (b : ByteArray) (pos size : Nat) : Parse Unit := do
  unless pos ≤ b.size && size ≤ b.size - pos do throw "section extends past end of ELF file"

structure Section where
  name : Nat
  kind : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  entry : Nat

def readSection (b : ByteArray) (pos : Nat) : Parse Section := do
  bounded b pos 40
  return ⟨← number b pos 4, ← number b (pos+4) 4, ← number b (pos+8) 4,
    ← number b (pos+12) 4, ← number b (pos+16) 4,
    ← number b (pos+20) 4, ← number b (pos+24) 4, ← number b (pos+28) 4,
    ← number b (pos+36) 4⟩

def stringAt (b : ByteArray) (s : Section) (i : Nat) : Parse String := do
  unless i < s.size do throw "invalid string offset"
  bounded b s.offset s.size
  let mut endPos := s.offset + i
  let mut terminated := false
  for pos in [s.offset + i:s.offset + s.size] do
    if b[pos]? == some 0 then
      endPos := pos
      terminated := true
      break
  unless terminated do throw "unterminated symbol name"
  match String.fromUTF8? (b.extract (s.offset+i) endPos) with
  | some name => return name
  | none => throw "invalid UTF-8 symbol name"

structure Function where
  name : String
  code : List RV32.Encoded
  deriving Repr, Inhabited

/-- Whether the header says that the code has 16-bit instructions: the flag
[`EF_RISCV_RVC`](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-elf.adoc). -/
def usesHalves (b : ByteArray) : Parse Bool := do
  return (← number b 36 4) % 2 == 1

/-- The processors that the roadmap names, by their number in the
[public list](https://gabi.xinuos.com/elf/a-emachine.html). Files for RH850 and V850
[use both 36 and 87](https://sourceware.org/git/?p=binutils-gdb.git;a=blob;f=bfd/elf32-v850.c). -/
def processorName (machine : Nat) : Option String :=
  match machine with
  | 243 => some "RISC-V"
  | 40 => some "Arm"
  | 183 => some "AArch64"
  | 62 => some "x86-64"
  | 44 => some "TriCore"
  | 20 => some "PowerPC"
  | 21 => some "PowerPC"
  | 8 => some "MIPS"
  | 83 => some "AVR"
  | 94 => some "Xtensa"
  | 36 => some "RH850 or V850"
  | 87 => some "RH850 or V850"
  | 42 => some "SuperH"
  | _ => none

private def attrError := "damaged .riscv.attributes section"

/-- Reads an unsigned variable-length integer and returns the next position. -/
private def attrNumber (b : ByteArray) (pos limit : Nat) : Parse (Nat × Nat) := do
  let mut value := 0
  let mut factor := 1
  for i in [pos:min limit (pos + 10)] do
    let byte := (b[i]!).toNat
    value := value + (byte % 128) * factor
    if byte < 128 then return (value, i + 1)
    factor := factor * 128
  throw attrError

/-- Reads a zero-terminated UTF-8 string within its container. -/
private def attrText (b : ByteArray) (pos limit : Nat) : Parse (String × Nat) := do
  for i in [pos:limit] do
    if b[i]! == 0 then
      let some text := String.fromUTF8? (b.extract pos i) | throw attrError
      return (text, i + 1)
  throw attrError

/-- Checks a length that includes its container header and returns the end position. -/
private def attrLength (b : ByteArray) (pos limit head : Nat) : Parse Nat := do
  unless pos + 4 ≤ limit do throw attrError
  let n ← number b pos 4
  unless n ≥ head && n ≤ limit - (pos + 4 - head) do throw attrError
  return pos + 4 - head + n

/-- Finds multiplication extensions in a 32-bit RISC-V architecture name. -/
private def archMultiply (name : String) : Parse Bool := do
  unless name.startsWith "rv32" do throw attrError
  let parts := name.splitOn "_"
  let base := (parts.headD "").drop 4 |>.toString
  let letters := base.toList.filter (fun c => c.isAlpha)
  let named := parts.drop 1 |>.any fun p =>
    let ext := String.ofList (p.toList.takeWhile fun c => c.isAlpha)
    ext == "m" || ext == "g" || ext == "zmmul"
  return letters.contains 'm' || letters.contains 'g' || named

/-- Reads RISC-V ELF attributes and reports whether they name multiplication support.
A missing attributes section returns false; a malformed section is an error. -/
def attributesMultiply (b : ByteArray) : Parse Bool := do
  let start ← number b 32 4
  let stride ← number b 46 2
  let count ← number b 48 2
  unless stride ≥ 40 && count > 0 do throw "unsupported ELF section table"
  bounded b start (stride * count)
  let mut found := false
  let mut multiply := false
  for i in [0:count] do
    let s ← readSection b (start + i * stride)
    if s.kind == 0x70000003 then
      if found then throw attrError
      found := true
      unless s.offset ≤ b.size && s.size ≤ b.size - s.offset do throw attrError
      let endPos := s.offset + s.size
      unless s.size > 0 && b[s.offset]! == 65 do throw attrError
      let mut pos := s.offset + 1
      for _ in [0:s.size] do
        if pos == endPos then break
        let partEnd ← attrLength b pos endPos 4
        let (vendor, next) ← attrText b (pos + 4) partEnd
        if vendor == "riscv" then
          let mut sub := next
          for _ in [0:s.size] do
            if sub == partEnd then break
            let (tag, afterTag) ← attrNumber b sub partEnd
            let subEnd ← attrLength b afterTag partEnd (afterTag - sub + 4)
            if tag == 1 then
              let mut item := afterTag + 4
              for _ in [0:s.size] do
                if item == subEnd then break
                let (key, afterKey) ← attrNumber b item subEnd
                if key % 2 == 1 then
                  let (value, nextItem) ← attrText b afterKey subEnd
                  if key == 5 then
                    let hasM ← archMultiply value
                    multiply := multiply || hasM
                  item := nextItem
                else
                  let (_, nextItem) ← attrNumber b afterKey subEnd
                  item := nextItem
            sub := subEnd
        pos := partEnd
  return multiply

/-- Reads the `e_machine` field (bytes 18 and 19), respecting the file's byte order. -/
def machineOf (b : ByteArray) : Parse Nat := do
  let first ← number b 18 1
  let second ← number b 19 1
  let data ← number b 5 1
  if data == 1 then return first + 256 * second
  if data == 2 then return 256 * first + second
  throw s!"damaged ELF header: byte 5 has value {data}"

/-- The guide for adding a processor, on GitHub. -/
def processorGuide := "https://github.com/Runitupshawty/matchmark/blob/main/docs/adding-a-processor.md"

/-- Why `claim` cannot read this file: the processor it is for, and what `claim` reads. -/
def whyNotReadable (b : ByteArray) : Parse String := do
  let elfClass ← number b 4 1
  let data ← number b 5 1
  if elfClass != 1 && elfClass != 2 then
    return s!"damaged ELF header: byte 4 has value {elfClass}"
  if data != 1 && data != 2 then
    return s!"damaged ELF header: byte 5 has value {data}"
  let machine ← machineOf b
  let name := match processorName machine with
    | some n => s!"{n} (ELF machine {machine})"
    | none => s!"an unknown processor (ELF machine {machine})"
  let mut msg := s!"this file is for {name}"
  unless elfClass == 1 do msg := msg ++ "; it is 64-bit"
  unless data == 1 do msg := msg ++ "; it stores the highest byte of a number first"
  return msg ++ "; Matchmark reads 32-bit little-endian RISC-V files; see " ++
    s!"{processorGuide} to add your processor"

/-- A supported ELF file and its sections. -/
structure File where
  bytes : ByteArray
  /-- Linked addresses count from the start of memory. -/
  linked : Bool
  /-- The code has 16-bit instructions. -/
  compressed : Bool
  sections : Array Section

/-- A function or a variable defined in a file. -/
structure Symbol where
  name : String
  address : Nat
  size : Nat
  /-- The number of its section. -/
  «section» : Nat

/-- Checks the header and reads the section table. -/
def File.read (b : ByteArray) : Parse File := do
  bounded b 0 52
  unless (← number b 0 4) == 0x464c457f do throw "not an ELF file"
  unless (← number b 4 1) == 1 do throw (← whyNotReadable b)
  unless (← number b 5 1) == 1 do throw (← whyNotReadable b)
  unless (← number b 6 1) == 1 && (← number b 20 4) == 1 do throw "unsupported ELF version"
  let typ ← number b 16 2
  unless typ == 1 || typ == 2 || typ == 3 do throw "ELF is not an object or linked program"
  unless (← number b 18 2) == 243 do throw (← whyNotReadable b)
  let compressed ← usesHalves b
  let start ← number b 32 4
  let stride ← number b 46 2
  let count ← number b 48 2
  unless stride ≥ 40 && count > 0 do throw "unsupported ELF section table"
  bounded b start (stride * count)
  let mut sections := #[]
  for i in [0:count] do
    sections := sections.push (← readSection b (start + i * stride))
  return ⟨b, typ != 1, compressed, sections⟩

/-- Reads defined symbols of the requested kind. -/
def File.symbols (f : File) (kind : Nat) : Parse (Array Symbol) := do
  let b := f.bytes
  let mut result := #[]
  let hasSymtab := f.sections.any (·.kind == 2)
  for sym in f.sections do
    if sym.kind == 2 || (sym.kind == 11 && !hasSymtab) then
      unless sym.entry ≥ 16 && sym.size % sym.entry == 0 do throw "invalid symbol table"
      bounded b sym.offset sym.size
      let some strings := f.sections[sym.link]? | throw "invalid symbol string table"
      unless strings.kind == 3 do throw "invalid symbol string table"
      for i in [0:sym.size / sym.entry] do
        let p := sym.offset + i * sym.entry
        let info ← number b (p+12) 1
        let idx ← number b (p+14) 2
        if info % 16 == kind && idx != 0 then
          let name ← stringAt b strings (← number b p 4)
          result := result.push ⟨name, ← number b (p+4) 4, ← number b (p+8) 4, idx⟩
  return result

/-- Reads and checks one function's instructions. -/
def File.code (f : File) (s : Symbol) : Parse (List RV32.Encoded) := do
  let b := f.bytes
  let name := s.name
  let size := s.size
  let compressed := f.compressed
  if size == 0 then throw s!"function {name} has no size"
  unless size % (if compressed then 2 else 4) == 0 do
    throw s!"function {name} has a size that is not a whole number of instructions"
  let some code := f.sections[s.«section»]? | throw "invalid function section"
  unless code.kind == 1 do throw "function is not in a code section"
  let value := s.address
  let base := if f.linked then code.addr else 0
  unless value ≥ base do throw "function address is before its section"
  unless value % (if compressed then 2 else 4) == 0 do
    throw s!"function {name} starts at an invalid address {value}"
  let rel := value - base
  unless rel ≤ code.size && size ≤ code.size - rel do throw "function extends past its section"
  bounded b code.offset code.size
  for reloc in f.sections do
    if (reloc.kind == 4 || reloc.kind == 9) &&
        (reloc.info == s.«section» || (f.linked && reloc.info == 0)) then
      let min := if reloc.kind == 4 then 12 else 8
      unless reloc.entry ≥ min && reloc.size % reloc.entry == 0 do throw "invalid relocation table"
      bounded b reloc.offset reloc.size
      for j in [0:reloc.size / reloc.entry] do
        let addr ← number b (reloc.offset + j * reloc.entry) 4
        let kind ← number b (reloc.offset + j * reloc.entry + 4) 1
        let width := if kind == 18 || kind == 19 then 8 else if kind == 44 || kind == 45 then 2 else 4
        let pos := if !f.linked then addr else addr - base
        if addr ≥ (if !f.linked then 0 else base) && pos + width > rel && pos < rel + size then
          throw (s!"function {name} has code that needs relocation by the linker; " ++
            "compile with -mno-relax or use a linked program")
  let mut words := #[]
  if compressed then
    let mut halves := #[]
    for j in [0:size / 2] do
      halves := halves.push (BitVec.ofNat 16 (← number b (code.offset + rel + j*2) 2))
    words := (← (ClaimFile.split halves.toList).mapError fun e => s!"function {name}: {e}").toArray
  else
    for j in [0:size / 4] do
      words := words.push (.word (BitVec.ofNat 32 (← number b (code.offset + rel + j*4) 4)))
  return words.toList

/-- Reads a section name from the section-name string table. -/
def File.sectionName (f : File) (s : Section) : Parse String := do
  let idx ← number f.bytes 50 2
  let some names := f.sections[idx]? | throw "invalid section name table"
  unless names.kind == 3 do throw "invalid section name table"
  stringAt f.bytes names s.name

/-- Lists the functions with a given name. -/
def functions (b : ByteArray) (wanted : String) : Parse (Array Function) := do
  let f ← File.read b
  let syms := (← f.symbols 2).filter (·.name == wanted)
  syms.mapM fun s => return ⟨s.name, ← f.code s⟩

def select (b : ByteArray) (name : String) : Parse (List RV32.Encoded) := do
  let found := (← functions b name).filter (·.name == name)
  if found.isEmpty then throw s!"no function named {name}"
  if found.size != 1 then throw s!"more than one function named {name}"
  let some first := found[0]? | throw s!"no function named {name}"
  return first.code

/--
How many bytes below the `sp` of the start the code takes for a stack frame: the lowest point that `sp` gets
to. `none` means that the code changes `sp` in a way that is not read here, so no frame can be named.

One form changes `sp` and is read: `addi sp, sp, constant`, which the 16-bit instructions `c.addi` and
`c.addi16sp` mean too. Every other instruction that writes `sp` (a register added to it, a value moved or
loaded into it) gives `none`, and so does a place that the code gets to with two different `sp`, such as a loop
that lowers it in each round.

The instructions are followed from the first one along branches and jumps. A path ends at a return, at a jump
out of the code and at an instruction that the model does not cover: no verdict is about a run that gets
further.
-/
def frame (code : List RV32.Encoded) : Option Nat := Id.run do
  let instructions := code.toArray
  -- `sp`, counted from its value at the start, when the instruction with this number is reached
  let mut reached : Array (Option Int) := Array.replicate instructions.size none
  let mut todo : List (Nat × Int) := [(0, 0)]
  let mut lowest : Int := 0
  -- each instruction is followed once and adds at most two places, so this many steps are enough
  for _ in [0:2 * instructions.size + 1] do
    let (index, sp) :: rest := todo | break
    todo := rest
    let some instruction := instructions[index]? | continue
    if let some seen := reached[index]?.join then
      if seen != sp then return none
      continue
    reached := reached.set! index (some sp)
    let some decoded := instruction.decode | continue
    let written : Option RV32.Reg := match decoded with
      | .reg _ rd _ _ | .imm _ rd _ _ | .lui rd _ | .load _ rd _ _ => some rd
      | .branch .. | .jump _ | .store .. | .ret => none
    let mut after := sp
    if written == some 2#5 then
      let .imm .add _ rs value := decoded | return none
      unless rs == 2#5 do return none
      after := sp + value.toInt
      lowest := min lowest after
    let target (offset : RV32.Word) := (RV32.target code index offset).toList.map (·, after)
    todo := todo ++ match decoded with
      | .ret => []
      | .jump offset => target offset
      | .branch _ _ _ offset => (index + 1, after) :: target offset
      | _ => [(index + 1, after)]
  return some (-lowest).toNat

def claim (left right : System.FilePath) (name : String) : IO String := do
  let read (path : System.FilePath) : IO (List RV32.Encoded × Bool × Bool) := do
    let bytes ← IO.FS.readBinFile path
    let words ← IO.ofExcept <| (select bytes name).mapError fun e => IO.userError s!"{path}: {e}"
    let compressed ← IO.ofExcept <| (usesHalves bytes).mapError IO.userError
    let multiply ← IO.ofExcept <| (attributesMultiply bytes).mapError fun e => IO.userError s!"{path}: {e}"
    return (words, compressed, multiply)
  let a ← read left
  let b ← read right
  let processor := "rv32i" ++ (if a.2.2 || b.2.2 then "m" else "") ++
    (if a.2.1 || b.2.1 then "c" else "")
  -- the larger frame of the two sides; none if `sp` of one side cannot be followed
  let size := (do return max (← frame a.1) (← frame b.1) : Option Nat).getD 0
  let stack := if size == 0 then [] else
    [("assume", Lean.Json.arr #[Lean.Json.mkObj [("register", "sp"), ("multipleOf", Lean.toJson (16 : Nat))]]),
     ("memory", Lean.Json.arr #[Lean.Json.mkObj [("name", "stack"), ("at", "sp"),
       ("offset", Lean.toJson (-(size : Int))), ("bytes", Lean.toJson size), ("access", "scratch")]])]
  return (Lean.Json.mkObj ([("format", Lean.toJson (if size == 0 then 1 else 2 : Nat)),
    ("processor", Lean.toJson processor),
    ("left", Lean.toJson (a.1.map RV32.Encoded.toHex)), ("right", Lean.toJson (b.1.map RV32.Encoded.toHex)),
    ("mayDiffer", Lean.toJson #["a1-a7", "t0-t6"])] ++ stack)).pretty ++ "\n"

end Matchmark.Elf
