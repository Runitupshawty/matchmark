/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Tests.Suite

namespace Tests.Elf
open Matchmark

def handAttributes (file : ByteArray) (arch : String) : ByteArray := Id.run do
  let text := arch.toUTF8.data
  let subSize := text.size + 7
  let partSize := subSize + 10
  let bytes : Array UInt8 := #[65, UInt8.ofNat partSize, 0, 0, 0, 114, 105, 115, 99, 118, 0,
    1, UInt8.ofNat subSize, 0, 0, 0, 5] ++ text ++ #[0]
  let mut result := file.set! 0x2f0 (UInt8.ofNat bytes.size)
  for i in [0:bytes.size] do
    result := result.set! (0x9f + i) bytes[i]!
  return result

/-- What `Elf.frame` finds in code of 32-bit instructions, or of those that are given. -/
def frames : List Result :=
  let words (label : String) (code : List RV32.Word) (want : Option Nat) :=
    check s!"frame, {label}: {repr (Elf.frame (code.map .word))}" (Elf.frame (code.map .word) == want)
  let lower := 0xff010113#32   -- addi sp, sp, -16
  let lower32 := 0xfe010113#32 -- addi sp, sp, -32
  let raise := 0x01010113#32   -- addi sp, sp, 16
  let raise48 := 0x03010113#32 -- addi sp, sp, 48
  let ret := 0x00008067#32
  [words "no instructions" [] (some 0),
    words "sp stays" [0x00150513#32, ret] (some 0),
    words "lowered and raised" [lower, raise, ret] (some 16),
    words "raised only" [raise, ret] (some 0),
    words "lowered twice" [lower, lower32, raise48, ret] (some 48),
    words "lowered again after an early return" [lower, 0x00050663#32, raise, ret, lower32, raise48, ret] (some 48),
    words "a loop that restores sp" [lower, raise, 0xfe051ce3#32, ret] (some 16),
    words "a loop that lowers sp" [lower, 0xffdff06f#32] none,
    words "one place with two values of sp" [0x00050463#32, lower, ret] none,
    words "a jump out of the code" [lower, 0x0400006f#32] (some 16),
    words "nothing after an instruction outside the model" [lower, 0x00000073#32, lower32] (some 16),
    words "a register is added to sp" [lower, 0x00510133#32, ret] none,
    words "sp from another register" [lower, 0xff040113#32, ret] none,
    words "sp from a copy of it" [lower, 0x01010413#32, lower32, 0xff040113#32, raise, ret] (some 48),
    words "sp from a changed copy" [lower, 0x01010413#32, 0x00042403#32, 0xff040113#32, ret] none,
    words "a register is moved to sp" [0x00050113#32, ret] none,
    words "sp is loaded" [0x00052103#32, ret] none,
    words "lui sets sp" [0x00001137#32, ret] none,
    words "another operation on sp" [0xff017113#32, ret] none,
    words "sp is only read" [0xfc010293#32, ret] (some 0),
    check "frame, 16-bit instructions" <|
      Elf.frame [.half 0x1141#16, .half 0x7139#16, .half 0x0141#16, .half 0x8082#16] == some 80,
    -- c.addi sp, -16; c.mv s0, sp; c.addi sp, -16; c.mv sp, s0; c.addi sp, 16; ret
    check "frame, 16-bit copies of sp" <|
      Elf.frame [.half 0x1141#16, .half 0x840a#16, .half 0x1141#16, .half 0x8122#16, .half 0x0141#16,
        .half 0x8082#16] == some 32,
    check "frame, a 16-bit load into sp" <| Elf.frame [.half 0x4102#16, .half 0x8082#16] == none]

/-- What a claim says about a function: its arguments, those it perhaps reads, its results, stack and memory. -/
private def described (f : Lean.Json) : Except String String := do
  let regs (key : String) : Except String String := return " ".intercalate (← f.getObjValAs? (List String) key)
  let parts ← f.getObjValAs? (List Lean.Json) "memory"
  let memory ← parts.mapM fun (m : Lean.Json) => do
    return s!" {← m.getObjValAs? String "at"}+{← m.getObjValAs? Nat "offset"}:{← m.getObjValAs? Nat "bytes"} " ++
      (← m.getObjValAs? String "access")
  let returns := if ← f.getObjValAs? Bool "returns" then "" else ", never returns"
  return s!"{← f.getObjValAs? String "name"}({← regs "arguments"}|{← regs "mayRead"}) -> {← regs "results"}, " ++
    s!"stack {← f.getObjValAs? Nat "stack"}{String.join memory}{returns}"

/--
Makes the claims about functions of two files. Each has its name, how many instructions each piece of code has on the
left and on the right, and what the claim says about it and about those that are only named.
-/
private def claims (old new : System.FilePath) (cases : List (String × List Nat × List Nat × List String)) :
    IO (List Result) :=
  cases.mapM fun (name, left, right, want) => do
    let text ← Elf.claim old new name
    let read : Except String (List Nat × List Nat × List String) := do
      let claim ← Lean.Json.parse text
      let sizes (side : String) := do
        (← claim.getObjValAs? (List Lean.Json) side).mapM fun piece =>
          return (← piece.getObjValAs? (List String) "code").length
      let functions := (← claim.getObjVal? "function") :: (← claim.getObjValAs? (List Lean.Json) "calls")
      return (← sizes "left", ← sizes "right", ← functions.mapM described)
    let loads ← IO.FS.withTempDir fun dir => do
      IO.FS.writeFile (dir / "claim.json") text
      return (← (ClaimFile.loadAny (dir / "claim.json")).toBaseIO).isOk
    return check s!"claim about {name}: {repr read}" (loads && read.toOption == some (left, right, want))

/-- Claims about functions with calls. -/
def withCalls : IO Result := do
  let (old, new) := ("Tests/data/elf-calls-old.elf", "Tests/data/elf-calls-new.elf")
  let g := "g(a0|) -> a0, stack 16"
  let all := "a0 a1 a2 a3 a4 a5 a6 a7"
  let ext := s!"ext(|{all}) -> a0, stack 4096"
  let cases : List (String × List Nat × List Nat × List String) := [
    ("twice", [7], [7], ["twice(a0|) -> a0, stack 32", g]),
    -- `inner`, `outer` and `part` are only in one file
    ("helped", [7, 6, 10], [7, 7], ["helped(a0|) -> a0, stack 48", g, "seven(|) -> a0, stack 0"]),
    ("no_arguments", [11], [11], ["no_arguments(|) -> a0, stack 16", "seven(|) -> a0, stack 0"]),
    ("nine_arguments", [19], [19], ["nine_arguments(a0|) -> a0, stack 32",
      s!"nine({all}|) -> a0, stack 0 sp+0:4 scratch"]),
    -- the file does not have the code of `ext`
    ("no_code", [8], [8], ["no_code(a0|a2 a3 a4 a5 a6 a7) -> a0, stack 4112", ext]),
    ("outside_call", [1], [1], [s!"outside_call(|{all}) -> a0, stack 4096", ext]),
    ("nobody_reads", [10], [10], ["nobody_reads(a0|) -> a0, stack 32", "g(a0|) -> , stack 16"]),
    -- `same` returns its argument and no instruction of it reads that
    ("through", [6], [6], ["through(a0|) -> a0, stack 32", g, "same(|a0) -> a0, stack 0"]),
    ("other_call", [6], [6], ["other_call(a0|) -> a0, stack 32", g, "same(|a0) -> a0, stack 0"]),
    -- the first argument is an address in the stack, which can differ
    ("local", [9], [9], ["local(a0|) -> a0, stack 32", "put(a1|a0) -> , stack 0"]),
    ("recursive", [7], [7], ["recursive(a0|) -> a0, stack 4128", "count(a0|) -> a0, stack 4112"]),
    ("count", [14], [14], ["count(a0|) -> a0, stack 4112", "seven(|) -> a0, stack 0"]),
    -- a function with a variable number of arguments stores all registers that can hold one
    ("variable", [4], [4], ["variable(a0|a3 a4 a5 a6 a7) -> a0, stack 48",
      "sum(a0|a1 a2 a3 a4 a5 a6 a7) -> a0, stack 48"]),
    ("tail", [2], [3], ["tail(a0|) -> a0, stack 16", g]),
    -- `pair` reads `a1` in one file only, and the two frames have 16 and 32 bytes
    ("uneven", [6], [6], ["uneven(a0 a1|) -> a0, stack 32", "pair(a0|a1) -> a0, stack 0"]),
    -- the second piece is `rare.cold`
    ("rare", [7, 4], [7, 4], ["rare(a0 a1|) -> a0, stack 32", g])]
  let results ← claims old new cases
  let refused ← Cli.respond ["claim", old, new, "--function", "nowhere"]
  let withoutCalls ← Elf.claim old new "sum"
  return .all <| results ++ [
    check s!"a call to no function: {refused.1}" (refused.2 == 3 && refused.1.contains
      "elf-calls-old.elf: the call at 0x000011fc leads to 0x0000124c, where no function begins"),
    check "code without calls gets no format 3" (withoutCalls.contains "\"format\": 2")]

/--
Claims about code that calls functions that never return, or that do so only on one path or in one file. Each caller
lowers `sp` in front of the call. Behind it is an instruction that a branch gets to without that, and which returns
`a0`: so a claim that follows the way behind the call has a result, and cannot tell how much stack there is.
-/
def withoutReturn : IO (List Result) :=
  claims "Tests/data/elf-never-old.elf" "Tests/data/elf-never-new.elf" [
    ("calls_stop", [5], [5], ["calls_stop(a0 a1|) -> a0, stack 16", "stop(|) -> , stack 0, never returns"]),
    ("calls_halt", [5], [5], ["calls_halt(a0 a1|) -> a0, stack 16", "halt(a0|) -> , stack 0, never returns"]),
    -- `ping` and `pong` call each other
    ("calls_ping", [5], [5], ["calls_ping(a0 a1|) -> a0, stack 4112", "ping(a0|) -> , stack 4096, never returns"]),
    ("calls_maybe", [5], [5], ["calls_maybe(a0 a1|) -> a0, stack 4096", "maybe(a0|) -> a0, stack 0"]),
    -- it returns in the new file only
    ("calls_changes", [5], [5], ["calls_changes(a0 a1|) -> a0, stack 4096", "changes(|a0) -> a0, stack 0"]),
    -- it ends in a loop, behind instructions outside of the model
    ("calls_passes", [5], [5], ["calls_passes(a0 a1|a2 a3 a4 a5 a6 a7) -> a0, stack 4112",
      "passes(|a0 a1 a2 a3 a4 a5 a6 a7) -> , stack 4096, never returns"]),
    -- one path ends in a loop, and the other one in a jump through a register
    ("calls_away", [5], [5], ["calls_away(a0 a1|a2 a3 a4 a5 a6 a7) -> a0, stack 4112",
      "away(a0|a1 a2 a3 a4 a5 a6 a7) -> a0, stack 4096"]),
    -- the old one calls `inner`, which only the old file has, and that calls `stop`
    ("calls_inner", [5, 1], [5], ["calls_inner(a0 a1|) -> a0, stack 16", "stop(|) -> , stack 0, never returns"])]

/-- Instructions outside of the model behind which a function goes on for certain, and others. -/
def passed : List Result :=
  let whichOf (codes : List RV32.Encoded) := (codes.filter Elf.isPassed).map (·.toHex)
  -- jalr a2; csrci mstatus,8; csrr a0,mhartid; ecall; wfi; amoadd.w a0,a2,(a1); flw fa0,0(a0); fsw fa0,0(a0);
  -- fmadd.s fa0,fa0,fa1,fa2; fadd.s fa0,fa0,fa1; c.jalr a2
  let yes : List RV32.Encoded := [0x000600e7#32, 0x30047073#32, 0xf1402573#32, 0x00000073#32, 0x10500073#32,
    0x00c5a52f#32, 0x00052507#32, 0x00a52027#32, 0x60b57543#32, 0x00b57553#32].map .word ++ [.half 0x9602#16]
  -- jr a2; ret; jalr t0,a2; ebreak; mret; sret; c.jr a2; c.ebreak; c.add a2,a1
  let no : List RV32.Encoded := [0x00060067#32, 0x00008067#32, 0x000602e7#32, 0x00100073#32, 0x30200073#32,
    0x10200073#32].map .word ++ [.half 0x8602#16, .half 0x9002#16, .half 0x962e#16]
  [check s!"a function goes on behind them: {whichOf yes}" (whichOf yes == yes.map (·.toHex)),
    check s!"it perhaps does not go on behind them: {whichOf no}" (whichOf no == [])]

def suite : Suite := ⟨"Elf", fun _ => do
  let fileM ← IO.FS.readBinFile "Tests/data/elf-m.o"
  let compressed ← IO.FS.readBinFile "Tests/data/elf-compressed.o"
  let compressedEdge ← IO.FS.readBinFile "Tests/data/elf-compressed-edge.o"
  let object ← IO.FS.readBinFile "Tests/data/elf-left.o"
  let right ← IO.FS.readBinFile "Tests/data/elf-right.o"
  let other ← IO.FS.readBinFile "Tests/data/elf-c-assembly.o"
  let linked ← IO.FS.readBinFile "Tests/data/elf-linked.elf"
  let duplicate ← IO.FS.readBinFile "Tests/data/elf-duplicate.o"
  let edge ← IO.FS.readBinFile "Tests/data/elf-edge.o"
  let reloc ← IO.FS.readBinFile "Tests/data/elf-reloc.o"
  let adjacent ← IO.FS.readBinFile "Tests/data/elf-reloc-adjacent.o"
  let overlap ← IO.FS.readBinFile "Tests/data/elf-reloc-overlap.o"
  let symbolSummary (bytes : ByteArray) : Elf.Parse (Array (String × Nat)) := do
    let f ← Elf.File.read bytes
    let symbols ← f.symbols 2
    return symbols.map fun s => (s.name, s.size)
  let sectionSummary : Elf.Parse (String × Nat × String × Nat) := do
    let f ← Elf.File.read object
    let some text := f.sections[1]? | throw "missing text"
    let some data := f.sections[2]? | throw "missing data"
    return (← f.sectionName text, text.flags, ← f.sectionName data, data.flags)
  let brokenSectionName : Elf.Parse String := do
    let f ← Elf.File.read object
    let some text := f.sections[1]? | throw "missing text"
    f.sectionName { text with name := 9999 }
  let expected := #[0x00155793, 0x55555737, 0x55570713, 0x00e7f7b3, 0x40f50533,
    0x333337b7, 0x33378793, 0x00f57733, 0x00255513, 0x00f57533, 0x00a70733,
    0x00475793, 0x00e787b3, 0x0f0f1737, 0xf0f70713, 0x00e7f7b3, 0x0087d713,
    0x00f707b3, 0x0107d513, 0x00f50533, 0x03f57513, 0x00008067]
  let compressedExpected : List RV32.Encoded := [
    .word 0x00155793#32, .word 0x55555737#32, .word 0x55570713#32, .half 0x8ff9#16, .half 0x8d1d#16,
    .word 0x333337b7#32, .word 0x33378793#32, .word 0x00f57733#32, .half 0x8109#16, .half 0x8d7d#16,
    .half 0x972a#16, .word 0x00475793#32, .half 0x97ba#16, .word 0x0f0f1737#32, .word 0xf0f70713#32,
    .half 0x8ff9#16, .word 0x0087d713#32, .half 0x97ba#16, .word 0x0107d513#32, .half 0x953e#16,
    .word 0x03f57513#32, .half 0x8082#16]
  let expectedRight := #[0x55555737, 0x00155793, 0x55570713, 0x00e7f7b3, 0x40f50533,
    0x333337b7, 0x33378793, 0x00255713, 0x00f77733, 0x00f57533, 0x00e50533,
    0x00455793, 0x0f0f1737, 0x00a787b3, 0xf0f70713, 0x00e7f7b3, 0x0087d713,
    0x00f707b3, 0x0107d513, 0x00f50533, 0x03f57513, 0x00008067]
  let wordsAre (b : ByteArray) (want : Array Nat) := match Elf.select b "example" with
    | .ok words => words == (want.toList.map fun n => .word (BitVec.ofNat 32 n))
    | .error _ => false
  let answer ← Cli.respond ["claim", "Tests/data/elf-left.o", "Tests/data/elf-right.o", "--function", "example"]
  let jsonClaim ← Cli.respond ["claim", "Tests/data/elf-left.o", "Tests/data/elf-right.o",
    "--function", "example", "--json"]
  let mixed ← Elf.claim "Tests/data/elf-compressed.o" "Tests/data/elf-left.o" "example"
  let mixedReverse ← Elf.claim "Tests/data/elf-left.o" "Tests/data/elf-compressed.o" "example"
  let plain ← Elf.claim "Tests/data/elf-left.o" "Tests/data/elf-right.o" "example"
  let readClaim (text : String) : IO Bool := IO.FS.withTempDir fun dir => do
    let path := dir / "claim.json"
    IO.FS.writeFile path text
    let result ← (ClaimFile.loadAny path).toBaseIO
    return result.isOk
  let mixedRead ← readClaim mixed
  let reverseRead ← readClaim mixedReverse
  let plainRead ← readClaim plain
  let headerBeforeAttributes ← IO.FS.withTempDir fun dir => do
    let path := dir / "unsupported.o"
    let unsupported := fileM.set! 18 40
    IO.FS.writeBinFile path unsupported
    let good ← Cli.respond ["claim", path.toString, "Tests/data/elf-left.o", "--function", "example"]
    IO.FS.writeBinFile path (unsupported.set! 0x9f 0)
    let broken ← Cli.respond ["claim", path.toString, "Tests/data/elf-left.o", "--function", "example"]
    return good == broken && good.1.contains "Arm (ELF machine 40)"
  let claimM ← Elf.claim "Tests/data/elf-m.o" "Tests/data/elf-left.o" "example"
  let claimMReverse ← Elf.claim "Tests/data/elf-left.o" "Tests/data/elf-m.o" "example"
  let noSection ← IO.FS.withTempDir fun dir => do
    let path := dir / "no-attributes.o"
    IO.FS.writeBinFile path (fileM.set! 0x2e0 0)
    Elf.claim path "Tests/data/elf-left.o" "example"
  let claimMac ← Elf.claim "Tests/data/elf-left.o" "Tests/data/elf-mac.o" "example"
  let claimMacReverse ← Elf.claim "Tests/data/elf-mac.o" "Tests/data/elf-left.o" "example"
  let handM := handAttributes fileM "rv32im"
  let handZ := handAttributes fileM "rv32i_zmmul"
  let handPlain := handAttributes fileM "rv32i"
  let damaged (b : ByteArray) := match Elf.attributesMultiply b with
    | .error e => e.startsWith "damaged .riscv.attributes section"
    | .ok _ => false
  let duplicateAttrs := (((fileM.set! 0x2b8 3).set! 0x2b9 0).set! 0x2ba 0).set! 0x2bb 0x70
  let unterminatedNumber := ((handM.set! 0x2f0 12).set! 0xa0 11).set! 0xaa 128
  let unterminatedText := handM.set! (0x9f + 23) 65
  let longNumber := Id.run do
    let mut b := handZ
    for i in [0:11] do b := b.set! (0xaa + i) 128
    return b
  let rightError ← IO.FS.withTempDir fun dir => do
    let path := dir / "right-damaged.o"
    IO.FS.writeBinFile path (fileM.set! 0x9f 0)
    let answer ← Cli.respond ["claim", "Tests/data/elf-left.o", path.toString, "--function", "example"]
    return answer.1.contains s!"{path}: damaged .riscv.attributes section"
  let badArch := handAttributes fileM "badarch"
  let mut cutsOk := true
  let mut bitsOk := true
  for n in [0:24] do
    let cut := handM.set! 0x2f0 (UInt8.ofNat n)
    if n != 1 && !damaged cut then cutsOk := false
    for bit in [0:8] do
      let b := handM[0x9f + n]!
      let changed := handM.set! (0x9f + n) (b ^^^ (1 <<< bit).toUInt8)
      match Elf.attributesMultiply changed with
      | .ok _ => pure ()
      | .error e =>
        unless e.startsWith "damaged .riscv.attributes section" do bitsOk := false
  let adjacentWords := match Elf.select adjacent "next" with
    | .ok words => words == [.word 0x00008067#32]
    | .error _ => false
  let matchesWords (b : ByteArray) := match Elf.select b "example" with
    | .ok words => words == (expected.toList.map fun n => .word (BitVec.ofNat 32 n))
    | .error _ => false
  let message (b : ByteArray) : String := match Elf.select b "example" with
    | .error e => e
    | .ok _ => ""
  let aarch64 := message ((object.set! 4 2).set! 18 0xB7)
  let armMsg := message (object.set! 18 40)
  let bigEndian := message (((object.set! 5 2).set! 18 0).set! 19 0xF3)
  let unknownMsg := message (object.set! 18 250)
  let both64Big := message ((((object.set! 4 2).set! 5 2).set! 18 0).set! 19 0xF3)
  let damagedClass := [0, 3, 255].all fun n =>
    message (object.set! 4 (UInt8.ofNat n)) == s!"damaged ELF header: byte 4 has value {n}"
  let damagedData := [0, 3, 255].all fun n =>
    message (object.set! 5 (UInt8.ofNat n)) == s!"damaged ELF header: byte 5 has value {n}"
  let bothDamaged := message ((object.set! 4 3).set! 5 7)
  -- as 64-bit files, so that RISC-V is rejected too
  let namesAll := [("RISC-V", 243), ("Arm", 40), ("AArch64", 183), ("x86-64", 62), ("TriCore", 44), ("PowerPC", 20),
    ("PowerPC", 21), ("MIPS", 8), ("AVR", 83), ("Xtensa", 94), ("RH850 or V850", 36), ("RH850 or V850", 87),
    ("SuperH", 42)].all fun (name, machine) =>
      (message ((object.set! 4 2).set! 18 (UInt8.ofNat machine))).startsWith
        s!"this file is for {name} (ELF machine {machine}); it is 64-bit;"
  let mut truncatedOk := true
  let mut changedOk := true
  for n in [0:object.size] do
    match Elf.select (object.extract 0 n) "example" with
    | .ok words => if words != (expected.toList.map fun n => .word (BitVec.ofNat 32 n)) then truncatedOk := false
    | .error _ => pure ()
    for bit in [0:8] do
      let some byte := object[n]? | throw <| IO.userError "bad test index"
      let changed := object.set! n (byte ^^^ (1 <<< bit).toUInt8)
      match Elf.select changed "example" with
      | .ok words =>
        match Elf.number changed 0x154 4 with
        | .ok size => if words.length * 4 != size then changedOk := false
        | .error _ => changedOk := false
      | .error _ => pure ()
  let mut compressedTruncated := true
  let mut compressedChanged := true
  for n in [0:compressed.size] do
    match Elf.select (compressed.extract 0 n) "example" with
    | .ok code => if code != compressedExpected then compressedTruncated := false
    | .error _ => pure ()
    for bit in [0:8] do
      let some byte := compressed[n]? | throw <| IO.userError "bad test index"
      let changed := compressed.set! n (byte ^^^ (1 <<< bit).toUInt8)
      match Elf.select changed "example" with
      | .ok code =>
        match Elf.number changed 0x14c 4 with
        | .ok size => if (code.map RV32.Encoded.size).sum != size then compressedChanged := false
        | .error _ => compressedChanged := false
      | .error _ => pure ()
  let relocation := match Elf.select reloc "calls_other" with
    | .error e => e.contains "relocation"
    | .ok _ => false
  let unsized := match Elf.select edge "unsized" with
    | .error e => e.contains "no size"
    | .ok _ => false
  let repeated := match Elf.select duplicate "duplicate" with
    | .error e => e.contains "more than one"
    | .ok _ => false
  let missing := match Elf.select object "missing" with
    | .error e => e.contains "no function"
    | .ok _ => false
  let calls ← withCalls
  let withoutReturn ← withoutReturn
  return .all <| frames ++ passed ++ withoutReturn ++ [
    calls,
    check "header error precedes damaged attributes" headerBeforeAttributes,
    check "attributes m" ((Elf.attributesMultiply handM).toOption == some true),
    check "attributes zmmul" ((Elf.attributesMultiply handZ).toOption == some true),
    check "attributes without m" ((Elf.attributesMultiply handPlain).toOption == some false),
    check "attributes vendor length" (damaged (handM.set! 0xa0 1)),
    check "attributes duplicate" (damaged duplicateAttrs),
    check "attributes number exceeds ten bytes" (damaged longNumber),
    check "damaged right file is named" rightError,
    check "attributes unterminated number" (damaged unterminatedNumber),
    check "attributes unterminated text" (damaged unterminatedText),
    check "attributes invalid architecture" (damaged badArch),
    check "attributes absent" (noSection.contains "rv32i" && !(noSection.contains "rv32im")),
    check "attributes bad marker" (damaged (handM.set! 0x9f 0)),
    check "attributes truncated" cutsOk,
    check "attributes changed bits" bitsOk,
    check "fixture rv32im" (claimM.contains "rv32im" && claimMReverse.contains "rv32im"),
    check "fixture rv32imac" (claimMac.contains "rv32imc" && claimMacReverse.contains "rv32imc"),
    check "mixed claim names rv32ic" (mixed.contains "rv32ic" && mixedRead),
    check "reversed mixed claim names rv32ic" (mixedReverse.contains "rv32ic" && reverseRead),
    check "plain claim names rv32i" (plain.contains "rv32i" && !(plain.contains "rv32ic") && plainRead),
    check "compressed truncation" compressedTruncated,
    check "compressed bit changes" compressedChanged,
    check "compressed instructions match objdump"
      ((Elf.select compressed "example").toOption == some compressedExpected),
    check "even address" ((Elf.select compressedEdge "even").toOption == some [.half 0x8082#16]),
    check "odd address" (match Elf.select compressedEdge "odd" with
      | .error e => e.startsWith "function odd starts at an invalid address"
      | _ => false),
    check "incomplete instruction" (match Elf.select compressedEdge "incomplete" with
      | .error e => e.startsWith "function incomplete: the code ends in the middle"
      | _ => false),
    check "compressed relocation before function"
      ((Elf.select compressedEdge "after").toOption == some [.half 0x8082#16]),
    check "compressed relocation inside function" (!(Elf.select compressedEdge "before").isOk),
    check "all edge function symbols" ((symbolSummary edge).toOption == some #[("duplicate", 4), ("unsized", 0)]),
    check "duplicate function symbols" ((symbolSummary duplicate).toOption ==
      some #[("duplicate", 4), ("duplicate", 4), ("unsized", 0)]),
    check "section names and flags" (sectionSummary.toOption == some (".text", 6, ".data", 3)),
    check "damaged section name" (!brokenSectionName.isOk),
    check "object words match objdump" (matchesWords object),
    check "right C example words match objdump" (wordsAre right expectedRight),
    check "other C example words match objdump" (wordsAre other #[0x00b56533, 0x00008067]),
    check "linked words match objdump" (matchesWords linked),
    check "wrong processor" (!(Elf.select (object.set! 18 0) "example").isOk),
    check "wrong byte order" (!(Elf.select (object.set! 5 2) "example").isOk),
    check "names AArch64 for a 64-bit file" (aarch64.startsWith
      "this file is for AArch64 (ELF machine 183); it is 64-bit;"),
    check "names Arm for an Arm file" (armMsg.startsWith "this file is for Arm (ELF machine 40);"),
    check "names the processor for a big-endian file" (bigEndian.startsWith
      "this file is for RISC-V (ELF machine 243); it stores the highest byte of a number first;"),
    check "names every processor of the roadmap" namesAll,
    check "gives the number for an unknown processor" (unknownMsg.startsWith
      "this file is for an unknown processor (ELF machine 250);"),
    check "says what claim reads and links the guide" (aarch64 ==
      ("this file is for AArch64 (ELF machine 183); it is 64-bit; " ++
       "Matchmark reads 32-bit little-endian RISC-V files; see " ++
       "https://github.com/Runitupshawty/matchmark/blob/main/docs/adding-a-processor.md to add your processor")),
    check "damaged class bytes" damagedClass,
    check "damaged byte order bytes" damagedData,
    check "both header bytes damaged" (bothDamaged == "damaged ELF header: byte 4 has value 3"),
    check "64-bit big-endian file" (both64Big.startsWith
      "this file is for RISC-V (ELF machine 243); it is 64-bit; it stores the highest byte of a number first;"),
    check "compressed flag accepts ordinary instructions" ((Elf.select (object.set! 36 1) "example").isOk),
    check "missing function" missing,
    check "unsized function" unsized,
    check "duplicate functions" repeated,
    check "unresolved relocation" relocation,
    check "preceding single-instruction relocation does not overlap" adjacentWords,
    check "preceding call relocation overlaps" (!(Elf.select overlap "next").isOk),
    check "claim rejects --json"
      (jsonClaim.2 == 3 && jsonClaim.1.contains "error" && !(jsonClaim.1.contains "mayDiffer")),
    check "claim command produces JSON" (answer.2 == 0 && answer.1.contains "00155793"),
    check "truncation never changes accepted words" truncatedOk,
    check "single-bit changes preserve the declared word count" changedOk]⟩
end Tests.Elf
