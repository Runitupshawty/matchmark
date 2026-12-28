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
  kind : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  entry : Nat

def readSection (b : ByteArray) (pos : Nat) : Parse Section := do
  bounded b pos 40
  return ⟨← number b (pos+4) 4, ← number b (pos+12) 4, ← number b (pos+16) 4,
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

/-- Why `claim` cannot read this file: the processor it is for, and what can be read today. -/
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
  return msg ++ "; matchmark claim reads 32-bit little-endian RISC-V files today; see " ++
    s!"{processorGuide} to add your processor"

/-- List all defined, sized function symbols and their instruction words. -/
def functions (b : ByteArray) (wanted : String) : Parse (Array Function) := do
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
  let mut result := #[]
  let hasSymtab := sections.any (·.kind == 2)
  for sym in sections do
    if sym.kind == 2 || (sym.kind == 11 && !hasSymtab) then
      unless sym.entry ≥ 16 && sym.size % sym.entry == 0 do throw "invalid symbol table"
      bounded b sym.offset sym.size
      let some strings := sections[sym.link]? | throw "invalid symbol string table"
      unless strings.kind == 3 do throw "invalid symbol string table"
      for i in [0:sym.size / sym.entry] do
        let p := sym.offset + i * sym.entry
        let info ← number b (p+12) 1
        let idx ← number b (p+14) 2
        let name ← if info % 16 == 2 && idx != 0 then stringAt b strings (← number b p 4) else pure ""
        if info % 16 == 2 && idx != 0 && wanted == name then
          let size ← number b (p+8) 4
          if size == 0 then throw s!"function {name} has no size"
          unless size % (if compressed then 2 else 4) == 0 do
            throw s!"function {name} has a size that is not a whole number of instructions"
          let some code := sections[idx]? | throw "invalid function section"
          unless code.kind == 1 do throw "function is not in a code section"
          let value ← number b (p+4) 4
          let base := if typ == 1 then 0 else code.addr
          unless value ≥ base do throw "function address is before its section"
          unless value % (if compressed then 2 else 4) == 0 do
            throw s!"function {name} starts at an invalid address {value}"
          let rel := value - base
          unless rel ≤ code.size && size ≤ code.size - rel do throw "function extends past its section"
          bounded b code.offset code.size
          for reloc in sections do
            if (reloc.kind == 4 || reloc.kind == 9) &&
                (reloc.info == idx || (typ != 1 && reloc.info == 0)) then
              let min := if reloc.kind == 4 then 12 else 8
              unless reloc.entry ≥ min && reloc.size % reloc.entry == 0 do throw "invalid relocation table"
              bounded b reloc.offset reloc.size
              for j in [0:reloc.size / reloc.entry] do
                let addr ← number b (reloc.offset + j * reloc.entry) 4
                let kind ← number b (reloc.offset + j * reloc.entry + 4) 1
                let width := if kind == 18 || kind == 19 then 8 else if kind == 44 || kind == 45 then 2 else 4
                let pos := if typ == 1 then addr else addr - base
                if addr ≥ (if typ == 1 then 0 else base) && pos + width > rel && pos < rel + size then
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
          result := result.push ⟨name, words.toList⟩
  return result

def select (b : ByteArray) (name : String) : Parse (List RV32.Encoded) := do
  let found := (← functions b name).filter (·.name == name)
  if found.isEmpty then throw s!"no function named {name}"
  if found.size != 1 then throw s!"more than one function named {name}"
  let some first := found[0]? | throw s!"no function named {name}"
  return first.code

def claim (left right : System.FilePath) (name : String) : IO String := do
  let read (path : System.FilePath) : IO (Array String × Bool) := do
    let bytes ← IO.FS.readBinFile path
    let words ← IO.ofExcept <| (select bytes name).mapError fun e => IO.userError s!"{path}: {e}"
    let compressed ← IO.ofExcept <| (usesHalves bytes).mapError IO.userError
    return (words.toArray.map RV32.Encoded.toHex, compressed)
  let a ← read left
  let b ← read right
  let processor := if a.2 || b.2 then "rv32ic" else "rv32i"
  return (Lean.Json.mkObj [("format", Lean.toJson (1 : Nat)), ("processor", Lean.toJson processor),
    ("left", Lean.toJson a.1), ("right", Lean.toJson b.1),
    ("mayDiffer", Lean.toJson #["a1-a7", "t0-t6"])]).pretty ++ "\n"

end Matchmark.Elf
