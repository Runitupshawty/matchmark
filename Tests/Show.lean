/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Show
import Tests.Suite
import Tests.ArmDecode

/-! Checks the text that people get to read. -/

namespace Tests.Show

open Matchmark RV32

/-- Instruction words, as the assembler makes them, and their text. -/
def instructions : List (Encoded × String) := [
  (0x952e#16, "add a0, a0, a1"),
  (0x4148#16, "lw a0, 4(a0)"),
  (0xc42a#16, "sw a0, 8(sp)"),
  (0x7139#16, "addi sp, sp, -64"),
  (0x8082#16, "ret"),
  (0x9002#16, "(not covered by the model)"),
  (0x00b50533#32, "add a0, a0, a1"),
  (0x40b50533#32, "sub a0, a0, a1"),
  (0x00b51533#32, "sll a0, a0, a1"),
  (0x00b52533#32, "slt a0, a0, a1"),
  (0x00b53533#32, "sltu a0, a0, a1"),
  (0x00b54533#32, "xor a0, a0, a1"),
  (0x00b55533#32, "srl a0, a0, a1"),
  (0x40b55533#32, "sra a0, a0, a1"),
  (0x00b56533#32, "or a0, a0, a1"),
  (0x00b57533#32, "and a0, a0, a1"),
  (0x02b50533#32, "mul a0, a0, a1"),
  (0x02b51533#32, "mulh a0, a0, a1"),
  (0x02b52533#32, "mulhsu a0, a0, a1"),
  (0x02b53533#32, "mulhu a0, a0, a1"),
  (0x02b54533#32, "div a0, a0, a1"),
  (0x02b55533#32, "divu a0, a0, a1"),
  (0x02b56533#32, "rem a0, a0, a1"),
  (0x02b57533#32, "remu a0, a0, a1"),
  (0xfff50513#32, "addi a0, a0, -1"),
  (0x00151513#32, "slli a0, a0, 1"),
  (0x80052513#32, "slti a0, a0, -2048"),
  (0x00153513#32, "sltiu a0, a0, 1"),
  (0x7ff54513#32, "xori a0, a0, 2047"),
  (0x01f55513#32, "srli a0, a0, 31"),
  (0x41f55513#32, "srai a0, a0, 31"),
  (0x00156513#32, "ori a0, a0, 1"),
  (0x00157513#32, "andi a0, a0, 1"),
  (0x12345537#32, "lui a0, 0x12345"),
  (0x00058503#32, "lb a0, 0(a1)"),
  (0x0005c503#32, "lbu a0, 0(a1)"),
  (0x00059503#32, "lh a0, 0(a1)"),
  (0x0005d503#32, "lhu a0, 0(a1)"),
  (0x0045a503#32, "lw a0, 4(a1)"),
  (0x00a58023#32, "sb a0, 0(a1)"),
  (0x00a59023#32, "sh a0, 0(a1)"),
  (0x00a5a223#32, "sw a0, 4(a1)"),
  (0x00008067#32, "ret"),
  (0x00000000#32, "(not covered by the model)")]

def sample : Claim where
  left := [0x00b57533#32, 0x00008067#32]
  right := [0x00008067#32]
  assume := [.below 10#5 0x80000000#32, .eq 11#5 7#32]
  mayDiffer := [11, 12, 13, 5, 6, 7, 28, 29, 1]

def text : String :=
"Left:
  00b57533  and a0, a0, a1
  00008067  ret
Right:
  00008067  ret
Inputs: every input with a0 below 0x80000000 (unsigned) and a1 = 0x00000007
Compared: the return address and all registers except a1-a3, t0-t4, ra
"

def plain : String :=
"Left:
Right:
Inputs: every input
Compared: the return address and all registers
"

#guard Show.condition (.signed 10#5 8) == "a0 from -128 to 127 (signed)"
#guard Show.condition (.signed 11#5 16) == "a1 from -32768 to 32767 (signed)"

def memorySample : Claim :=
  let a : Part := ⟨10#5, 0#32, 64, .read⟩
  let b : Part := ⟨11#5, 0#32, 4, .write⟩
  ⟨[], [], [.multipleOf 10#5 4, .apart a b], [5, 6, 7, 28, 29, 30, 31],
    [a, b, ⟨2#5, 0xffffffe0#32, 32, .scratch⟩], []⟩

def memoryText : String :=
"Left:
Right:
Inputs: every input with a0 a multiple of 4 and no byte in both the 64 bytes from a0 and the 4 bytes from a1
Memory: the code may use these parts, with the registers as they are at the start:
  64 bytes from a0: read
  4 bytes from a1: read and write
  32 bytes from sp - 32: read and write, not compared
Compared: the return address, all registers except t0-t6, and every byte of memory that is not only in parts marked \"not compared\"
This is plain memory: no devices, no other threads and no interrupts, and the code does not change itself.
"

def armSample : Armv6M.Claim where
  left := [0x4008#16, 0x4770#16]
  right := [0xf000#16, 0x4770#16]
  assume := [.eq 0 7#32, .below 13 0x20001000#32, .bit 14 0 true, .flag .c false]
  mayDiffer := [2, 3, 12, 14]
  compareFlags := true

def armText : String :=
"Left:
  4008  ands r0, r1
  4770  bx lr
Right:
  f000  (not covered by the model)
  4770  bx lr
Inputs: every input with r0 = 0x00000007 and sp below 0x20001000 (unsigned) and bit 0 of lr = 1 and flag C = 0
Compared: the return address and all registers except r2, r3, r12, lr; flags must match
"

/-- Loads, and the words behind the return: one of them is no instruction. -/
def armLoads : Armv6M.Claim :=
  ⟨[0x4800, 0x4770, 0x5678, 0xffff], [0x4801, 0x4770, 0x5678, 0x1234], [], [], false, true⟩

def armLoadsText : String :=
"Left:
  4800  ldr r0, [pc, #0]  (loads 0xffff5678)
  4770  bx lr
  5678  (not run)
  ffff  (not run)
Right:
  4801  ldr r0, [pc, #4]  (loads nothing: the word is not in the listed code)
  4770  bx lr
  5678  (not run)
  1234  (not run)"

/--
`cmp r0, #0` and `beq` over the next instruction, `b` back to the start, a `bx r3`, and a halfword that nothing
leads to. On the right a branch to itself, one that leaves the code, one into the second half of an instruction
of 32 bits, and the last place of the list.
-/
def armBranches : Armv6M.Claim :=
  ⟨[0x2800, 0xd000, 0xe7fc, 0x4718, 0x3001], [0xd0fe, 0xd17f, 0xd200, 0xf000, 0xf801, 0xe7ff, 0x4770], [], [],
    false, false⟩

def armBranchesText : String :=
"Left:
  2800  cmp r0, #0
  d000  beq .+4 (to instruction 4)
  e7fc  b .-4 (to instruction 1)
  4718  bx r3
  3001  (not run)
Right:
  d0fe  beq .+0 (to instruction 1)
  d17f  bne .+258 (leads out of the listed code or into the middle of an instruction)
  d200  bcs .+4 (leads out of the listed code or into the middle of an instruction)
  f000  (not covered by the model)
  f801  (not covered by the model)
  e7ff  b .+2 (to instruction 7)
  4770  bx lr"

def armPlain : String :=
"Left:
Right:
Inputs: every input
Compared: the return address and all registers; flags may differ
The code does not return for an even lr, so nothing can be equivalent.
"

def markdown : String :=
"- Inputs: every input with a0 below 0x80000000 (unsigned) and a1 = 0x00000007
- Compared: the return address and all registers except a1-a3, t0-t4, ra

| Left | Right |
| --- | --- |
| `00b57533  and a0, a0, a1` | `00008067  ret` |
| `00008067  ret` |  |"

def memoryMarkdown : String :=
"- Inputs: every input with a0 a multiple of 4 and no byte in both the 64 bytes from a0 and the 4 bytes from a1
- Memory: the code may use these parts, with the registers as they are at the start:
  - 64 bytes from a0: read
  - 4 bytes from a1: read and write
  - 32 bytes from sp - 32: read and write, not compared
- Compared: the return address, all registers except t0-t6, and every byte of memory that is not only in parts marked \"not compared\"
- This is plain memory: no devices, no other threads and no interrupts, and the code does not change itself.

| Left | Right |
| --- | --- |"

def armMarkdown : String :=
"- Inputs: every input
- Compared: the return address and all registers; flags may differ
- The code does not return for an even lr, so nothing can be equivalent.

| Left | Right |
| --- | --- |
|  | `4770  bx lr` |"

/-- Text that tries to get out of the block that it is shown in. -/
def hostile : List String := [
  "`", "```", "````````", "a\n```\n# title", "a\r```\r<b>bold</b>", "   ```", "~~~",
  "| a | b |\n|---|---|", "<img src=x onerror=alert(1)>", "</code></pre><!--", "[link](https://example.com)",
  ""]

/--
Whether this is one block of code with all of the text in it: a fence of at least three backticks, the
text, and the same fence, where the text nowhere has that many backticks in a row.
-/
def contained (text : String) : Bool :=
  let block := Show.fenced text
  let fence := String.ofList (block.toList.takeWhile (· == '`'))
  fence.length ≥ 3 && block == s!"{fence}\n{text}\n{fence}" && !text.contains fence

/-- Conditions, and whether they leave only odd values for `lr`. -/
def armOdd : List (Armv6M.Cond × Bool) := [
  (.eq 14 3#32, true), (.eq 14 2#32, false), (.eq 13 3#32, false), (.below 14 2#32, false),
  (.bit 14 0 true, true), (.bit 14 0 false, false), (.bit 14 1 true, false), (.bit 13 0 true, false),
  (.flag .n true, false)]

/-- The conditions as assemblers write them, in the order in which the record counts them. -/
def conditionNames : List String :=
  ["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le"]

/-- How far this address is from the halfword `w`, which the record of branches has at the address `4 * w`. -/
def away (w target : Nat) : String :=
  if target < 4 * w then s!".-{4 * w - target}" else s!".+{target - 4 * w}"

def recordedText : List Nat → Option (Nat × String)
  | [w, 1, d, n, m] => some (w, s!"adds r{d}, r{n}, r{m}")
  | [w, 2, d, n, m] => some (w, s!"subs r{d}, r{n}, r{m}")
  | [w, 3, d, i] => some (w, s!"movs r{d}, #{i}")
  | [w, 4, d, m] => some (w, s!"ands r{d}, r{m}")
  | [w, 5, d, m] => some (w, s!"lsrs r{d}, r{m}")
  | [w, 6] => some (w, "bx lr")
  | [w, 7, d, m] => some (w, s!"eors r{d}, r{m}")
  | [w, 8, d, m] => some (w, s!"orrs r{d}, r{m}")
  | [w, 9, d, m] => some (w, s!"bics r{d}, r{m}")
  | [w, 10, d, m] => some (w, s!"mvns r{d}, r{m}")
  | [w, 11, d, n, i] => some (w, s!"adds r{d}, r{n}, #{i}")
  | [w, 12, d, n, i] => some (w, s!"subs r{d}, r{n}, #{i}")
  | [w, 13, d, i] => some (w, s!"adds r{d}, r{d}, #{i}")
  | [w, 14, d, i] => some (w, s!"subs r{d}, r{d}, #{i}")
  | [w, 15, d, n] => some (w, s!"rsbs r{d}, r{n}, #0")
  | [w, 16, d, m, i] => some (w, if i = 0 then s!"movs r{d}, r{m}" else s!"lsls r{d}, r{m}, #{i}")
  | [w, 17, d, m, i] => some (w, s!"lsrs r{d}, r{m}, #{i}")
  | [w, 18, d, m, i] => some (w, s!"asrs r{d}, r{m}, #{i}")
  | [w, 19, n, i] => some (w, s!"cmp r{n}, #{i}")
  | [w, 20, n, m] => some (w, s!"cmp {ClaimFile.armRegName (.ofNat 15 n)}, {ClaimFile.armRegName (.ofNat 15 m)}")
  | [w, 21, n, m] => some (w, s!"cmn r{n}, r{m}")
  | [w, 22, n, m] => some (w, s!"tst r{n}, r{m}")
  | [w, 23, d, m] => some (w, s!"lsls r{d}, r{m}")
  | [w, 24, d, m] => some (w, s!"asrs r{d}, r{m}")
  | [w, 25, d, m] => some (w, s!"rors r{d}, r{m}")
  | [w, 26, d, m] => some (w, s!"adcs r{d}, r{m}")
  | [w, 27, d, m] => some (w, s!"sbcs r{d}, r{m}")
  | [w, 28, d, m] => some (w, s!"sxtb r{d}, r{m}")
  | [w, 29, d, m] => some (w, s!"sxth r{d}, r{m}")
  | [w, 30, d, m] => some (w, s!"uxtb r{d}, r{m}")
  | [w, 31, d, m] => some (w, s!"uxth r{d}, r{m}")
  | [w, 32, d, m] => some (w, s!"rev r{d}, r{m}")
  | [w, 33, d, m] => some (w, s!"rev16 r{d}, r{m}")
  | [w, 34, d, m] => some (w, s!"revsh r{d}, r{m}")
  | [w, 35, d, m] => some (w, s!"mov {ClaimFile.armRegName (.ofNat 15 d)}, {ClaimFile.armRegName (.ofNat 15 m)}")
  | [w, 36, d, m] => some (w, s!"add {ClaimFile.armRegName (.ofNat 15 d)}, {ClaimFile.armRegName (.ofNat 15 m)}")
  | [w, 37] => some (w, "nop")
  | [w, 39, c, target] => some (w, s!"b{conditionNames.getD c ""} {away w target}")
  | [w, 40, target] => some (w, s!"b {away w target}")
  | [w, 41, m] => some (w, s!"bx {ClaimFile.armRegName (.ofNat 15 m)}")
  | _ => none

def suite : Suite where
  name := "text for people"
  run _ := do
    let lines ← IO.FS.lines "Tests/data/arm-decode.txt"
    let arm := lines.toList.filterMap fun line => do
      let (w, expected) ← (line.splitOn " ").mapM String.toNat? >>= recordedText
      if Tests.ArmDecode.reserved w then none else
        some <| check s!"Arm halfword {w}: expected {expected}, got {Show.armWord (.ofNat 16 w)}"
          (Show.armWord (.ofNat 16 w) == expected)
    return .all <| arm ++ [
    check "Arm adds" (Show.armWord 0x1888#16 == "adds r0, r1, r2"),
    check "Arm subs" (Show.armWord 0x1a88#16 == "subs r0, r1, r2"),
    check "Arm movs" (Show.armWord 0x2001#16 == "movs r0, #1"),
    check "Arm ands" (Show.armWord 0x4008#16 == "ands r0, r1"),
    check "Arm adcs" (Show.armWord 0x4148#16 == "adcs r0, r1"),
    check "Arm sbcs" (Show.armWord 0x4188#16 == "sbcs r0, r1"),
    check "Arm sxtb" (Show.armWord 0xb248#16 == "sxtb r0, r1"),
    check "Arm revsh" (Show.armWord 0xbac8#16 == "revsh r0, r1"),
    check "Arm lsrs" (Show.armWord 0x40c8#16 == "lsrs r0, r1"),
    check "Arm return" (Show.armWord 0x4770#16 == "bx lr"),
    check "Arm mov with high registers" (Show.armWord 0x46e6#16 == "mov lr, r12"),
    check "Arm mov to sp" (Show.armWord 0x4685#16 == "mov sp, r0"),
    check "Arm add with sp" (Show.armWord 0x44e8#16 == "add r8, sp"),
    check "Arm add of two low registers" (Show.armWord 0x4408#16 == "add r0, r1"),
    check "Arm nop" (Show.armWord 0xbf00#16 == "nop"),
    check "Arm load" (Show.armWord 0x4dff#16 == "ldr r5, [pc, #1020]"),
    check s!"Arm loads and numbers:\n{Show.armCode armLoads}" (Show.armCode armLoads == armLoadsText),
    check s!"Arm branches:\n{Show.armCode armBranches}" (Show.armCode armBranches == armBranchesText),
    check "an Arm branch as Markdown" <|
      (Show.markdownClaim (.armv6m armBranches)).contains "| `d000  beq .+4 (to instruction 4)` |",
    check "no warning about even lr if the code returns through another register" <|
      !(Show.armScope armBranches).contains "even lr",
    check "Arm loads without align" <|
      ((Show.armCode { armLoads with align := false }).splitOn "\n")[1]? ==
        some ("  4800  ldr r0, [pc, #0]  " ++
          "(loads nothing: the claim does not say that the code starts at a multiple of four)"),
    check "Arm scope with align" ((Show.armScope armLoads).contains "Both pieces of code start at a multiple of four."),
    check "Arm scope without align" (!(Show.armScope { armLoads with align := false }).contains "multiple of four"),
    check "no warning about even lr if the code writes lr" <|
      !(Show.armScope ⟨[0x46e6#16, 0x4770#16], [0x4770#16], [], [], false, false⟩).contains "even lr",
    check "an Arm claim" (Show.claimAny (.armv6m armSample) == armText),
    check "an Arm claim without conditions" (Show.claimAny (.armv6m ⟨[], [], [], [], false, false⟩) == armPlain),
    .all (armOdd.map fun (cond, odd) => check s!"a warning about even lr with {repr cond}"
      ((Show.armScope ⟨[], [], [cond], [], false, false⟩).contains "even lr" != odd)),
    check "a RISC-V claim among claims of any kind" (Show.claimAny (.rv32 sample) == text),
    check "a claim" (Show.claim sample == text),
    check "a memory claim" (Show.claim memorySample == memoryText),
    check "a positive part offset" (Show.part ⟨10#5, 12#32, 2, .read⟩ == "2 bytes from a0 + 12"),
    check "a fixed address and a single byte" (Show.part ⟨0#5, 1024#32, 1, .read⟩ == "1 byte from address 0x00000400"),
    check "a claim without conditions" (Show.claim ⟨[], [], [], [], [], []⟩ == plain),
    check s!"a claim as Markdown:\n{Show.markdownClaim (.rv32 sample)}"
      (Show.markdownClaim (.rv32 sample) == markdown),
    check s!"an Arm claim as Markdown" <|
      Show.markdownClaim (.armv6m ⟨[], [0x4770#16], [], [], false, false⟩) == armMarkdown,
    check "a difference as Markdown" (Show.markdownDifference "all registers 0" [("a0", "0x1", "0x2")] ==
      "With all registers 0:\n\n| Place | Left code | Right code |\n| --- | --- | --- |\n| a0 | `0x1` | `0x2` |"),
    .all (hostile.map fun text => check s!"a block of code holds {repr text}" (contained text)),
    check s!"a memory claim as Markdown:\n{Show.markdownClaim (.rv32 memorySample)}"
      (Show.markdownClaim (.rv32 memorySample) == memoryMarkdown),
    check "code of both sizes" (Show.code ⟨[0x952e#16, 0x00b50533#32, 0x8082#16], [], [], [], [], []⟩ ==
      "Left:\n  952e      add a0, a0, a1\n  00b50533  add a0, a0, a1\n  8082      ret\nRight:"),
    check "an input" (Show.input sample { registers := [(10#5, 5#32), (2#5, 0x80000000#32)] } ==
      "a0 = 0x00000005, sp = 0x80000000, all other registers 0"),
    check "the input of zeros" (Show.input sample {} == "all registers 0"),
    check "the input of zeros for a claim with memory" (Show.input memorySample {} == "all registers 0, all memory 0"),
    check "an input with memory" (Show.input memorySample
        { registers := [(10#5, 0x1000#32)], bytes := [(0x1004#32, 1#8), (0x1005#32, 0xff#8), (0x1007#32, 0#8)] } ==
      "a0 = 0x00001000, all other registers 0, memory at 0x00001004 = 01 ff, memory at 0x00001007 = 00, " ++
        "all other memory 0"),
    check "bytes in rows" (Show.rows ((List.range 20).map fun i => (0x100c#32 + .ofNat 32 i, i)) ==
      [(0x100c#32, List.range 4), (0x1010#32, (List.range 16).map (· + 4))]),
    check "a row ends with the memory" (Show.rows [(0xffffffff#32, 'a'), (0#32, 'b')] ==
      [(0xffffffff#32, ['a']), (0#32, ['b'])]),
    check "no rows" (Show.rows ([] : List (Word × Nat)) == [])] ++
    instructions.map fun (word, expected) =>
      check s!"{word.toHex} is {expected}, not {Show.word word}" (Show.word word == expected)

end Tests.Show
