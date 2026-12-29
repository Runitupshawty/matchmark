/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Input
import Matchmark.Trusted.ClaimFile

/-!
# Claims in words

What an answer says about its question: the inputs, the registers and the code. A mistake here does not
change a verdict, but it tells people that the verdict is about something else.
-/

set_option autoImplicit false

namespace Matchmark.Show

open RV32

def opName : Op → String
  | .add => "add" | .sub => "sub" | .sll => "sll" | .slt => "slt" | .sltu => "sltu"
  | .xor => "xor" | .srl => "srl" | .sra => "sra" | .or => "or" | .and => "and"
  | .mul => "mul" | .mulh => "mulh" | .mulhsu => "mulhsu" | .mulhu => "mulhu"
  | .div => "div" | .divu => "divu" | .rem => "rem" | .remu => "remu"

/-- An instruction as assembly text. -/
def word (i : Encoded) : String :=
  let reg := ClaimFile.regName
  match i.decode with
  | none => "(not covered by the model)"
  | some .ret => "ret"
  | some (.branch c a b offset) =>
    let name := match c with
      | .eq => "beq" | .ne => "bne" | .lt => "blt" | .ge => "bge" | .ltu => "bltu" | .geu => "bgeu"
    s!"{name} {reg a}, {reg b}, {offset.toInt}"
  | some (.jump offset) => s!"j {offset.toInt}"
  | some (.load op rd rs offset) =>
    let name := match op with
      | .byte => "lb" | .byteUnsigned => "lbu" | .half => "lh" | .halfUnsigned => "lhu" | .word => "lw"
    s!"{name} {reg rd}, {offset.toInt}({reg rs})"
  | some (.store op rs value offset) =>
    let name := match op with
      | .byte => "sb" | .half => "sh" | .word => "sw"
    s!"{name} {reg value}, {offset.toInt}({reg rs})"
  | some (.reg op rd rs1 rs2) => s!"{opName op} {reg rd}, {reg rs1}, {reg rs2}"
  | some (.imm op rd rs1 value) =>
    let name := if op = .sltu then "sltiu" else opName op ++ "i"
    s!"{name} {reg rd}, {reg rs1}, {value.toInt}"
  | some (.lui rd value) =>
    s!"lui {reg rd}, 0x{String.ofList (Nat.toDigits 16 (value.toNat / 4096))}"

/-- Register names, with runs such as `t0`, `t1`, `t2` written as `t0-t2`. -/
def registers (regs : List Reg) : String :=
  let follows (a b : String) : Bool :=
    match (a.drop 1).toString.toNat? with
    | some n => b == s!"{a.take 1}{n + 1}"
    | none => false
  let runs := regs.foldl (init := []) fun (runs : List (String × String)) reg =>
    let name := ClaimFile.regName reg
    match runs with
    | (first, last) :: rest =>
      if follows last name then (first, name) :: rest else (name, name) :: runs
    | [] => [(name, name)]
  ", ".intercalate <| runs.reverse.map fun (first, last) =>
    if first = last then first else s!"{first}-{last}"

/-- A part, described using the register values at entry. -/
def part (p : Part) : String :=
  let amount := if p.size == 1 then "1 byte" else s!"{p.size} bytes"
  if p.reg == 0#5 then s!"{amount} from address 0x{p.offset.toHex}"
  else
    let offset := p.offset.toInt
    let suffix := if offset == 0 then "" else if offset < 0 then s!" - {-offset}" else s!" + {offset}"
    s!"{amount} from {ClaimFile.regName p.reg}{suffix}"

def condition : Cond → String
  | .eq reg value => s!"{ClaimFile.regName reg} = 0x{value.toHex}"
  | .below reg value => s!"{ClaimFile.regName reg} below 0x{value.toHex} (unsigned)"
  | .multipleOf reg n => s!"{ClaimFile.regName reg} a multiple of {n}"
  | .signed reg bits =>
    s!"{ClaimFile.regName reg} from -{2 ^ (bits - 1)} to {2 ^ (bits - 1) - 1} (signed)"
  | .apart a b => s!"no byte in both the {part a} and the {part b}"

/-- Which inputs count. -/
def inputs (c : Claim) : String :=
  let conds := c.assume.map condition
  (if conds.isEmpty then "every input" else "every input with " ++ " and ".intercalate conds) ++
    if c.known.isEmpty then "" else
      (if conds.isEmpty then "" else ",") ++ " in which the parts with given numbers hold them"

/-- The given numbers for a part, if the claim has some for it. -/
def knownAt (c : Claim) (p : Part) : Option Known :=
  c.known.find? fun k => k.reg == p.reg && k.offset == p.offset

/-- How many bytes hold given numbers. -/
def givenBytes (k : Known) : String :=
  if k.bytes.length == 1 then "1 byte holds a given number" else s!"{k.bytes.length} bytes hold given numbers"

/-- What has to be the same at the end. -/
def compared (c : Claim) : String :=
  if c.memory.isEmpty then
    "the return address and all registers" ++
      if c.mayDiffer.isEmpty then "" else s!" except {registers c.mayDiffer}"
  else
    "the return address, all registers" ++
      (if c.mayDiffer.isEmpty then "" else s!" except {registers c.mayDiffer}") ++
      ", and every byte of memory that is not only in parts marked \"not compared\""

/-- Neighbours in memory in one row, as a hex dump has them: every multiple of 16 starts a new row. -/
def rows {α : Type} (places : List (Word × α)) : List (Word × List α) :=
  places.foldr (init := []) fun
    | (address, x), (next, row) :: rest =>
      if next = address + 1#32 ∧ next.toNat % 16 ≠ 0 then (address, x :: row) :: rest
      else (address, [x]) :: (next, row) :: rest
    | (address, x), [] => [(address, [x])]

/-- Bytes in the order of their addresses, such as `01 00 ff`. -/
def hex (row : List (BitVec 8)) : String :=
  " ".intercalate (row.map (·.toHex))

/--
What the registers hold when the code is entered, and the memory if the claim names some. Whatever is not
listed holds zero.
-/
def input (c : Claim) (input : Prove.Input) : String :=
  let registers := input.registers.map fun (reg, value) => s!"{ClaimFile.regName reg} = 0x{value.toHex}"
  let given := Prove.knownBytes c input.regs
  let shown := input.bytes.filter fun (address, byte) => given.lookup address != some byte
  let memory := (rows shown).map fun (address, row) => s!"memory at 0x{address.toHex} = {hex row}"
  let memory := memory ++ if given.isEmpty then [] else ["the given numbers in their parts"]
  let others (listed : List String) (what : String) :=
    listed ++ [if listed.isEmpty then s!"all {what} 0" else s!"all other {what} 0"]
  ", ".intercalate (others registers "registers" ++
    if c.memory.isEmpty && memory.isEmpty then [] else others memory "memory")

/-- Both pieces of code, one instruction per line. -/
def code (c : Claim) : String :=
  let side (name : String) (code : List Encoded) :=
    name :: code.map fun i => s!"  {if i.size = 2 then i.toHex ++ "    " else i.toHex}  {word i}"
  "\n".intercalate (side "Left:" c.left ++ side "Right:" c.right)

/-- What a verdict on this claim is about. -/
def scope (c : Claim) : String :=
  let memory := if c.memory.isEmpty then "" else
    "\nMemory: the code may use these parts, with the registers as they are at the start:\n" ++
      "\n".intercalate (c.memory.map fun p =>
        let access := match p.access with
          | .read => "read" | .write => "read and write" | .scratch => "read and write, not compared"
        s!"  {part p}: {access}" ++ (knownAt c p).elim "" (s!", {givenBytes ·}")) ++
      String.join ((c.known.filter fun k => !c.memory.any fun p => knownAt c p == some k).map fun k =>
        s!"\n  {part ⟨k.reg, k.offset, k.bytes.length, .read⟩}: {givenBytes k}")
  let plain := if c.memory.isEmpty then "" else
    "\nThis is plain memory: no devices, no other threads and no interrupts, and the code does not change itself."
  s!"Inputs: {inputs c}{memory}\nCompared: {compared c}{plain}"

/-- The whole claim. -/
def claim (c : Claim) : String :=
  s!"{code c}\n{scope c}\n"


/-- How far a branch goes from its own address, as assemblers write it. -/
def armOffset (offset : Int) : String :=
  let bytes := 2 * offset + 4
  if bytes < 0 then s!".-{-bytes}" else s!".+{bytes}"

def armWord (w : BitVec 16) : String :=
  let r (n : Armv6M.LowReg) := s!"r{n.toNat}"
  match Armv6M.decode w with
  | none => "(not covered by the model)"
  | some (.adds d n m) => s!"adds {r d}, {r n}, {r m}"
  | some (.subs d n m) => s!"subs {r d}, {r n}, {r m}"
  | some (.movs d i) => s!"movs {r d}, #{i.toNat}"
  | some (.ands d m) => s!"ands {r d}, {r m}"
  | some (.eors d m) => s!"eors {r d}, {r m}"
  | some (.orrs d m) => s!"orrs {r d}, {r m}"
  | some (.bics d m) => s!"bics {r d}, {r m}"
  | some (.mvns d m) => s!"mvns {r d}, {r m}"
  | some (.lsls d m) => s!"lsls {r d}, {r m}"
  | some (.lsrs d m) => s!"lsrs {r d}, {r m}"
  | some (.asrs d m) => s!"asrs {r d}, {r m}"
  | some (.rors d m) => s!"rors {r d}, {r m}"
  | some (.adcs d m) => s!"adcs {r d}, {r m}"
  | some (.sbcs d m) => s!"sbcs {r d}, {r m}"
  | some (.bytes op d m) =>
    let name := match op with
      | .sxth => "sxth" | .sxtb => "sxtb" | .uxth => "uxth" | .uxtb => "uxtb"
      | .rev => "rev" | .rev16 => "rev16" | .revsh => "revsh"
    s!"{name} {r d}, {r m}"
  | some (.addsConst d n i) => s!"adds {r d}, {r n}, #{i.toNat}"
  | some (.subsConst d n i) => s!"subs {r d}, {r n}, #{i.toNat}"
  | some (.rsbs d n) => s!"rsbs {r d}, {r n}, #0"
  | some (.lslsConst d m i) =>
    if i = 0#5 then s!"movs {r d}, {r m}" else s!"lsls {r d}, {r m}, #{i.toNat}"
  | some (.lsrsConst d m i) => s!"lsrs {r d}, {r m}, #{Armv6M.rightAmount i}"
  | some (.asrsConst d m i) => s!"asrs {r d}, {r m}, #{Armv6M.rightAmount i}"
  | some (.cmpConst n i) => s!"cmp {r n}, #{i.toNat}"
  | some (.cmp n m) => s!"cmp {ClaimFile.armRegName n}, {ClaimFile.armRegName m}"
  | some (.mov d m) => s!"mov {ClaimFile.armRegName d}, {ClaimFile.armRegName m}"
  | some (.add d m) => s!"add {ClaimFile.armRegName d}, {ClaimFile.armRegName m}"
  | some .nop => "nop"
  | some (.cmn n m) => s!"cmn {r n}, {r m}"
  | some (.tst n m) => s!"tst {r n}, {r m}"
  | some (.ldrPc t i) => s!"ldr {r t}, [pc, #{4 * i.toNat}]"
  | some (.branch c offset) =>
    let name := match c with
      | .eq => "beq" | .ne => "bne" | .cs => "bcs" | .cc => "bcc" | .mi => "bmi" | .pl => "bpl" | .vs => "bvs"
      | .vc => "bvc" | .hi => "bhi" | .ls => "bls" | .ge => "bge" | .lt => "blt" | .gt => "bgt" | .le => "ble"
    s!"{name} {armOffset offset.toInt}"
  | some (.jump offset) => s!"b {armOffset offset.toInt}"
  | some (.bx m) => s!"bx {ClaimFile.armRegName m}"

/-- Where a branch at this place leads, with the instructions counted from 1. Nothing for other instructions. -/
def armTarget (code : List (BitVec 16)) (index : Nat) (w : BitVec 16) : String :=
  let to (offset : Int) := match Armv6M.target code index offset with
    | some place => s!" (to instruction {place + 1})"
    | none => " (leads out of the listed code or into the middle of an instruction)"
  match Armv6M.decode w with
  | some (.branch _ offset) => to offset.toInt
  | some (.jump offset) => to offset.toInt
  | _ => ""

/-- The places at which a run can go on after this one, whatever the registers and flags hold. -/
def armNext (code : List (BitVec 16)) (index : Nat) : List Nat :=
  match code[index]?.map Armv6M.decode with
  | none | some (some (.bx _)) => []
  | some (some (.branch _ offset)) => (index + 1) :: (Armv6M.target code index offset.toInt).toList
  | some (some (.jump offset)) => (Armv6M.target code index offset.toInt).toList
  -- a processor may go on behind an instruction that the model does not cover
  | _ => [index + 1]

/-- Which halfwords some way through the code gets to. -/
def armReached (code : List (BitVec 16)) : Array Bool := Id.run do
  let mut reached := Array.replicate code.length false
  let mut waiting := [0]
  -- each place adds two others at most, and only once
  for _ in [:2 * code.length + 1] do
    match waiting with
    | [] => break
    | index :: rest =>
      if reached[index]? == some false then
        reached := reached.set! index true
        waiting := armNext code index ++ rest
      else waiting := rest
  return reached

/--
One line for each halfword. Those that no way through the code gets to are not run: they can be numbers that the
code loads. A load shows the word that it loads, or why it loads none.
-/
def armSide (name : String) (code : List (BitVec 16)) (aligned : Bool) : String :=
  let reached := armReached code
  let line (w : BitVec 16) (index : Nat) :=
    if reached[index]? != some true then s!"  {w.toHex}  (not run)" else
    match Armv6M.decode w with
    | some (.ldrPc _ offset) =>
      let loads := if !aligned then
          "loads nothing: the claim does not say that the code starts at a multiple of four"
        else match Armv6M.literal code index offset with
          | some v => s!"loads 0x{v.toHex}"
          | none => "loads nothing: the word is not in the listed code"
      s!"  {w.toHex}  {armWord w}  ({loads})"
    | _ => s!"  {w.toHex}  {armWord w}{armTarget code index w}"
  "\n".intercalate (name :: code.zipIdx.map fun (w, index) => line w index)

def armCode (c : Armv6M.Claim) : String :=
  armSide "Left:" c.left c.align ++ "\n" ++ armSide "Right:" c.right c.align

def armScope (c : Armv6M.Claim) : String :=
  let conds := c.assume.map fun
    | .eq r v => s!"{ClaimFile.armRegName r} = 0x{v.toHex}"
    | .below r v => s!"{ClaimFile.armRegName r} below 0x{v.toHex} (unsigned)"
    | .bit r i v => s!"bit {i.val} of {ClaimFile.armRegName r} = {if v then 1 else 0}"
    | .flag f v => s!"flag {ClaimFile.armFlagName f} = {if v then 1 else 0}"
  let inputs := if conds.isEmpty then "every input" else "every input with " ++ " and ".intercalate conds
  let regs := if c.mayDiffer.isEmpty then "" else
    " except " ++ ", ".intercalate (c.mayDiffer.map ClaimFile.armRegName)
  let flags := if c.compareFlags then "; flags must match" else "; flags may differ"
  let odd := c.assume.any fun
    | .eq r v => r.val == 14 && v.getLsbD 0
    | .bit r i v => r.val == 14 && i.val == 0 && v
    | _ => false
  let otherReturn := (c.left ++ c.right).any fun w => match Armv6M.decode w with
    | some (.mov d _) | some (.add d _) => d.val == 14
    | some (.bx m) => m.val != 14
    | _ => false
  let warning := if odd || otherReturn then "" else
    "\nThe code does not return for an even lr, so nothing can be equivalent."
  let start := if c.align then "\nBoth pieces of code start at a multiple of four." else ""
  s!"Inputs: {inputs}\nCompared: the return address and all registers{regs}{flags}{start}{warning}"

/-- `instruction 4`, `instructions 4 to 7` or `instructions 2, 4 to 7 and 9`, for numbers in rising order. -/
def instructions (numbers : List Nat) : String :=
  let runs := numbers.foldr (init := ([] : List (Nat × Nat))) fun n runs =>
    match runs with
    | (first, last) :: rest => if n + 1 = first then (n, last) :: rest else (n, n) :: runs
    | [] => [(n, n)]
  let parts := runs.map fun (first, last) => if first = last then s!"{first}" else s!"{first} to {last}"
  let listed := match parts.reverse with
    | last :: before :: earlier => ", ".intercalate (before :: earlier).reverse ++ " and " ++ last
    | _ => String.join parts
  (if numbers.length = 1 then "instruction " else "instructions ") ++ listed

/--
What to say below `equivalent` about code that it says little about: which instructions of each side no trial run
got to, and that neither side writes anything that is compared.
-/
def little (left right : List Nat) (nothingWritten : Bool) : List String :=
  ([("left", left), ("right", right)].filterMap fun (side, numbers) =>
    if numbers.isEmpty then none else some s!"No trial run got to {instructions numbers} of the {side} code.") ++
  (if nothingWritten then ["Neither side writes anything that is compared."] else [])

/-- Text from a file, with no character that could make it pose as other output (`ClaimFile.printable`). -/
def printable (line : String) : String := ClaimFile.printable line

/-- A name from a claim file. It cannot start a line of its own or move the cursor. -/
def named (f : Calls.Function) : String := printable f.name

def use : Calls.Use → String
  | .read => "read"
  | .write => "read and written"
  | .fill => "written in full, not read"
  | .scratch => "read, what is left there does not count"

/-- A part of memory that a called function gets, with the registers as they are at the call. -/
def given (p : Calls.Memory) : String :=
  s!"{part ⟨p.reg, p.offset, p.size, .read⟩} ({use p.use})"

/-- What a call of the function gives to it. -/
def gets (f : Calls.Function) : String :=
  let list (items : List String) := if items.isEmpty then "none" else ", ".intercalate items
  let may := if f.mayRead.isEmpty then "" else s!"; may read: {registers f.mayRead}"
  s!"registers: {list (if f.args.isEmpty then [] else [registers f.args])}{may}; memory: {list (f.memory.map given)}"

/-- The whole description of a function. -/
def description (f : Calls.Function) : String :=
  let list (items : List String) := if items.isEmpty then "none" else ", ".intercalate items
  let regs (r : List Reg) := if r.isEmpty then "none" else registers r
  "\n".intercalate <| [
    s!"{named f}: left at 0x{f.left.toHex}, right at 0x{f.right.toHex}",
    s!"  reads: {regs f.args}",
    s!"  may read: {regs f.mayRead}",
    s!"  returns something in: {regs f.results}",
    s!"  memory: {list (f.memory.map given)}",
    s!"  at each call: {list (f.assume.map condition)}",
    s!"  stack: {f.stack} bytes below the stack pointer"] ++
    if f.returns then [] else ["  never returns"]

/--
What the instruction at `pc` does to other functions: `call` is how far it jumps if it is a call. A jump, a
branch or the next instruction can also arrive at a function that is only named, and that is a call of it.
-/
def atCall (calls : List (Word × Calls.Function)) (code : List Calls.Piece) (pc : Word) (i : Encoded) : String :=
  let to (address : Word) := (calls.find? (·.1 == address)).map fun (_, f) => s!"{named f} ({gets f})"
  let next := pc + .ofNat 32 i.size
  let follows := (to next).elim "" fun g => s!"  then calls {g}"
  match Calls.callOffset i with
  | some offset =>
    let target := pc + offset
    match to target with
    | some g => s!"  calls {g}"
    | none =>
      if (Calls.fetch code target).isSome then s!"  calls the code at 0x{target.toHex}"
      else s!"  calls 0x{target.toHex}, where the claim has no code and no function"
  | none =>
    match i.decode with
    | some (.jump offset) => (to (pc + offset)).elim "" fun g => s!"  calls {g}"
    | some (.branch _ _ _ offset) => (to (pc + offset)).elim "" (fun g => s!"  if taken, calls {g}") ++ follows
    | some .ret => ""
    | _ => follows

/-- The pieces of code of one side, each instruction with its address. -/
def pieces (calls : List (Word × Calls.Function)) (code : List Calls.Piece) : List String :=
  code.flatMap fun p =>
    let lines := p.code.foldl (init := (p.start, [])) fun (pc, lines) i =>
      let raw := if i.size = 2 then i.toHex ++ "    " else i.toHex
      let text := match Calls.callOffset i with
        | some offset => s!"jal ra, {offset.toInt}"
        | none => word i
      (pc + .ofNat 32 i.size, s!"  0x{pc.toHex}  {raw}  {text}{atCall calls code pc i}" :: lines)
    lines.2.reverse

/--
A claim with calls: the functions, then both sides of the code. `more` is what is said behind the description of a
function; the function that is compared has the number 0, the named ones have the numbers from 1.
-/
def withCalls (c : Calls.Claim) (more : Nat → String := fun _ => "") : String :=
  "\n".intercalate <|
    [s!"Compared function: {description c.function}{more 0}"] ++
    (c.calls.zipIdx.map fun (f, i) => s!"Named function: {description f}{more (i + 1)}") ++
    ["Left:"] ++ pieces (c.calls.map fun f => (f.left, f)) c.left ++
    ["Right:"] ++ pieces (c.calls.map fun f => (f.right, f)) c.right

/-- One variable, with the words in it that count as addresses. -/
def variable_ (x : Variables.Variable) : String :=
  let kind := match x.kind with
    | .data => "data (read and written)"
    | .constant => "constant (only read, no function changes it)"
    | .code => "code (only its address counts)"
  let amount := if x.size == 1 then "1 byte" else s!"{x.size} bytes"
  let words := if x.addresses.isEmpty then "none"
    else "4-byte words from byte " ++ ", ".intercalate (x.addresses.map toString)
  s!"{printable x.name}: left at 0x{x.left.toHex}, right at 0x{x.right.toHex}, {amount}, {kind}\n" ++
    s!"  addresses in it: {words}"

/-- The registers of a function that hold an address, at the call and at the return. -/
def addressRegisters (f : Variables.Function) : String :=
  let regs (r : List Reg) := if r.isEmpty then "none" else registers r
  let back := (f.results ++ Calls.kept).eraseDups.filter f.addressAtReturn
  s!"\n  addresses at the call: {regs f.addressArgs}\n  addresses at the return: {regs back}"

/-- A claim about moved variables: the claim with calls, then what moved. -/
def withVariables (c : Variables.Claim) : String :=
  let gp := c.gp.elim "gp: the same value on both sides" fun (left, right) =>
    s!"gp: 0x{left.toHex} on the left, 0x{right.toHex} on the right"
  let addresses (number : Nat) := ((c.function :: c.calls)[number]?).elim "" addressRegisters
  "\n".intercalate <| withCalls (ClaimFile.unmoved c) addresses ::
    c.variables.map (fun x => s!"Variable: {variable_ x}") ++ [gp]

def claimAny : Challenge.AnyClaim → String
  | .rv32 c => claim c
  | .armv6m c => s!"{armCode c}\n{armScope c}\n"
  | .calls c => s!"{withCalls c}\n"

/--
Any text as a block of code in Markdown, where none of it means anything. The fence that ends the block
has more backticks than the text has in a row anywhere, so the text cannot end it.
-/
def fenced (text : String) : String :=
  let (_, longest) := text.toList.foldl (init := (0, 2)) fun (run, longest) c =>
    if c = '`' then (run + 1, max longest (run + 1)) else (0, longest)
  let fence := String.ofList (.replicate (longest + 1) '`')
  s!"{fence}\n{text}\n{fence}"

/-- A table in Markdown. Its cells must hold only words of Matchmark's own, never text from a file. -/
def table (head : List String) (rows : List (List String)) : String :=
  let row (cells : List String) := "| " ++ " | ".intercalate cells ++ " |"
  "\n".intercalate <| (head :: head.map (fun _ => "---") :: rows).map row

/-- What a verdict on this claim is about, as Markdown: the conditions, then both sides of the code. -/
def markdownClaim (c : Challenge.AnyClaim) : String :=
  let (scope, left, right) := match c with
    | .rv32 c =>
      let line (i : Encoded) := s!"`{i.toHex}  {word i}`"
      (scope c, c.left.map line, c.right.map line)
    | .armv6m c =>
      let side (code : List (BitVec 16)) := code.mapIdx fun (i : Nat) (w : BitVec 16) =>
        s!"`{w.toHex}  {armWord w}{armTarget code i w}`"
      (armScope c, side c.left, side c.right)
    | .calls _ => ("", [], [])
  let rows := (List.range (max left.length right.length)).map fun i =>
    [left.toArray.getD i "", right.toArray.getD i ""]
  -- the parts of memory are indented in the text, so they become a list of their own
  let item (line : String) : String := if line.startsWith "  " then "  - " ++ line.drop 2 else "- " ++ line
  match c with
  | .calls c => fenced (withCalls c)
  | _ => "\n".intercalate ((scope.splitOn "\n").map item) ++ "\n\n" ++ table ["Left", "Right"] rows

/-- An input that shows a difference, and the places that differ after it. -/
def markdownDifference (input : String) (places : List (String × String × String)) : String :=
  s!"With {input}:\n\n" ++ table ["Place", "Left code", "Right code"]
    (places.map fun (place, left, right) => [place, s!"`{left}`", s!"`{right}`"])

/-- A claim as its file gives it, and why it gets no verdict if that is already clear. -/
def loaded (l : ClaimFile.Loaded) : String :=
  claimAny l.claim ++ l.refused.elim "" fun reason => s!"No verdict: {reason}\n"

def asked : ClaimFile.Asked → String
  | .plain l => loaded l
  | .calls c refused => s!"{withCalls c}\n" ++ refused.elim "" fun reason => s!"No verdict: {reason}\n"
  | .variables c refused => s!"{withVariables c}\n" ++ refused.elim "" fun reason => s!"No verdict: {reason}\n"

end Matchmark.Show
