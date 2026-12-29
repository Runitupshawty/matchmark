/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Show
import Matchmark.Trusted.ClaimFile
import Tests.Suite
import Tests.Variables

/-! Checks that claim files mean what they say, and that anything unclear in them is refused. -/

namespace Tests.ClaimFile

open Matchmark RV32
open Matchmark.ClaimFile (loadAny names regName register render)

/-- Reads a RISC-V claim that may get a verdict. -/
def readFrom (file : System.FilePath) : IO (Except String Claim) := do
  match ← (loadAny file).toBaseIO with
  | .ok ⟨_, some reason⟩ => return .error s!"no verdict: {reason}"
  | .ok ⟨.rv32 c, none⟩ => return .ok c
  | .ok ⟨.armv6m _, none⟩ | .ok ⟨.calls _, none⟩ => return .error "this is a claim about other code"
  | .error e => return .error e.toString

/-- Reads a claim file with this text, in which `'` stands for `"`. -/
def read (dir : System.FilePath) (text : String) : IO (Except String Claim) := do
  let file := dir / "claim.json"
  IO.FS.writeFile file (text.replace "'" "\"")
  readFrom file

def example₁ : String :=
  "{'format': 1, 'processor': 'rv32i', 'left': ['00b57533', '00008067'], 'right': 'ret.bin',
    'assume': [{'register': 'a0', 'below': '0x80000000'}, {'register': 'x11', 'equals': '7'}],
    'mayDiffer': ['a1-a7', 'fp', 't0-t6']}"

/-- What `example₁` means. -/
def meaning₁ : Claim where
  left := [0x00b57533#32, 0x00008067#32]
  right := [0x00008067#32]
  assume := [.below 10#5 0x80000000#32, .eq 11#5 7#32]
  mayDiffer := [11, 12, 13, 14, 15, 16, 17, 8, 5, 6, 7, 28, 29, 30, 31]

/-- A claim file with some of its parts replaced, or with more after them. -/
def file (format := "1") (processor := "'rv32i'") (left := "['00008067']") (more := "") : String :=
  s!"\{'format': {format}, 'processor': {processor}, 'left': {left}, 'right': ['00008067']{more}}"

def assuming (conditions : String) : String := file (more := s!", 'assume': [{conditions}]")

def ignoring (registers : String) : String := file (more := s!", 'mayDiffer': [{registers}]")

/-- A claim file that may have 16-bit instructions. -/
def compressed (left : String) : String := file (processor := "'rv32ic'") (left := left)

/-- Claim files that are refused, and what the message says. -/
def refused : List (String × String) := [
  ("", "this is not valid JSON"),
  ("[]", "the key 'format' is missing"),
  (file (format := "2") (more := ", 'new': 1"), "unknown key 'new'"),
  (file (format := "'1'"), "format \"1\" is not supported"),
  (file (processor := "'other'"),
    "processor \"other\" is not supported, only \"rv32i\", \"rv32im\", \"rv32ic\", \"rv32imc\" or \"armv6-m\""),
  (file (processor := "'rv32icm'"), "processor \"rv32icm\" is not supported"),
  (file (processor := "'rv32m'"), "processor \"rv32m\" is not supported"),
  (file (processor := "'RV32IM'"), "processor \"RV32IM\" is not supported"),
  (file (processor := "'rv32im'") (more := ", 'surprise': 1"), "unknown key 'surprise'"),
  -- also in code that never runs, and in a file
  (file (left := "['00b50533', '00008067', '02b57533']"),
    "no verdict: rv32i processors do not have instruction 3 of the left code, 02b57533"),
  (file (left := "['00008067'], 'mayDiffer': []") |>.replace "'right': ['00008067']" "'right': 'mul.bin'",
    "no verdict: rv32i processors do not have instruction 1 of the right code, 02b50533"),
  (compressed "['02b50533', '8082']", "no verdict: rv32ic processors do not have instruction 1 of the left code, " ++
    "02b50533; for a processor that has it, the claim has to say \"rv32imc\""),
  (file (more := ", 'surprise': 1"), "unknown key 'surprise'"),
  (file (more := ", 'compareFlags': true"), "unknown key 'compareFlags'"),
  (file (more := ", 'align': 4"), "the key 'align' is only for armv6-m claims"),
  (file (format := "2") (more := ", 'align': 4"), "the key 'align' is only for armv6-m claims"),
  (file (format := "2") (processor := "'armv6-m'"), "format 2 is not supported for armv6-m"),
  (assuming "{'register':'a0','multipleOf':4}", "unknown key 'multipleOf'"),
  (assuming "{'register':'a0','signed':8}", "unknown key 'signed'"),
  (file (processor := "'armv6-m'") (more := ", 'assume': [{'register':'r0','signed':8}]"), "unknown key 'signed'"),
  (assuming "{'apart':['x','y']}", "unknown key 'apart'"),
  (assuming "{'flag': 'C', 'equals': 1}", "unknown key 'flag'"),
  (assuming "{'register': 'a0', 'bit': 0, 'equals': 1}", "unknown key 'bit'"),
  (file (more := ", 'left': []"), "duplicate object key \"left\""),
  (file (more := ", 'l\\u0065ft': []"), "duplicate object key \"left\""),
  (file (more := "} x"), "this is not valid JSON"),
  ("{'format': 1, 'processor': 'rv32i', 'right': []}", "the key 'left' is missing"),
  ("{'format': 1, 'left': [], 'right': []}", "the key 'processor' is missing"),
  (file (left := "7"), "left: a list is needed here"),
  (file (left := "[8067]"), "left: entry 1: a string is needed here"),
  (file (left := "['0000806']"), "'0000806' is not an instruction word of eight hexadecimal digits"),
  (file (left := "['00008067', '0000806g']"), "left: entry 2: '0000806g' is not an instruction"),
  (file (left := "['0x008067']"), "'0x008067' is not an instruction word"),
  (file (left := "'missing.bin'"), "missing.bin"),
  (file (left := "'empty.bin'"), "'empty.bin': 0 bytes are not a whole number of instruction words"),
  (file (left := "'odd.bin'"), "'odd.bin': 3 bytes are not a whole number of instruction words"),
  -- 16-bit instructions only under the name that says so, and never of an unclear size
  (file (left := "['8082']"), "'8082' is not an instruction word of eight hexadecimal digits"),
  (file (left := "'short.bin'"), "'short.bin': 2 bytes are not a whole number of instruction words"),
  (compressed "['0x8082']", "'0x8082' is not an instruction of four or eight hexadecimal digits"),
  (compressed "['808']", "'808' is not an instruction of four or eight hexadecimal digits"),
  (compressed "['80828082']", "'80828082' is not a 32-bit instruction, because its lowest two bits are not 11"),
  (compressed "['8082', '8067']", "left: entry 2: '8067' is not a 16-bit instruction"),
  (compressed "'empty.bin'", "'empty.bin': 0 bytes are not a whole number of halfwords"),
  (compressed "'odd.bin'", "'odd.bin': 3 bytes are not a whole number of halfwords"),
  (compressed "'cut.bin'", "'cut.bin': the code ends in the middle of a 32-bit instruction"),
  (file (more := ", 'assume': {}"), "assume: a list is needed here"),
  (assuming "7", "assume: entry 1: an object is needed here"),
  (assuming "{'register': 'a0', 'equals': '4294967296'}", "'4294967296' does not fit in 32 bits"),
  (assuming "{'register': 'a0', 'below': '0x100000000'}", "'0x100000000' does not fit in 32 bits"),
  (assuming "{'register': 'a0', 'equals': '1_000'}", "'1_000' is not a number such as 7 or 0x8"),
  (assuming "{'register': 'a0', 'equals': '-1'}", "'-1' is not a number"),
  (assuming "{'register': 'a0', 'equals': '0x'}", "'0x' is not a number"),
  (assuming "{'register': 'a0', 'equals': ''}", "'' is not a number"),
  (assuming "{'register': 'a0', 'equals': 'ff'}", "'ff' is not a number"),
  (assuming "{'register': 'a0', 'equals': 7}", "a string is needed here"),
  (assuming "{'register': 'a0', 'equals': '1', 'below': '2'}", "exactly one of the keys"),
  (assuming "{'register': 'a0'}", "exactly one of the keys 'equals' and 'below' is needed"),
  (assuming "{'equals': '1'}", "the key 'register' is missing"),
  (assuming "{'register': 'a0', 'above': '1'}", "unknown key 'above'"),
  (assuming "{'register': 'a0', 'register': 'a1', 'equals': '1'}", "duplicate object key"),
  (assuming "{'register': 'a0', 'equals': '1'}, {'register': 'a8', 'equals': '1'}",
    "assume: entry 2: unknown register 'a8'"),
  (assuming "{'register': 'a0-a1', 'equals': '1'}", "unknown register 'a0-a1'"),
  (file (more := ", 'mayDiffer': 'a0'"), "mayDiffer: a list is needed here"),
  (ignoring "'a0', 7", "mayDiffer: entry 2: a string is needed here"),
  (ignoring "'A0'", "unknown register 'A0'"),
  (ignoring "'x32'", "unknown register 'x32'"),
  (ignoring "'x01'", "unknown register 'x01'"),
  (ignoring "''", "unknown register ''"),
  (ignoring "'a2-t3'", "'a2-t3' is not a range of registers such as t0-t6"),
  (ignoring "'a3-a2'", "the range 'a3-a2' runs backwards"),
  (ignoring "'a5-a9'", "unknown register 'a8'"),
  (ignoring "'x0-x99999999999'", "is not a range of registers"),
  (ignoring "'a0-'", "is not a range of registers"),
  (ignoring "'a0-a1-a2'", "is not a range of registers")]

/-- A claim that looks random. Each number gives another one. Every second one has instructions of both sizes. -/
def anyClaim (n : Nat) : Claim :=
  let any (i : Nat) : Nat := (hash (n, i)).toNat
  let list {α : Type} (part longest : Nat) (item : Nat → α) : List α :=
    (List.range (any part % (longest + 1))).map fun i => item (100 * part + 2 * i)
  let word (i : Nat) : Word := .ofNat 32 (any i)
  let reg (i : Nat) : Reg := .ofNat 5 (any i)
  let encoded (i : Nat) : Encoded :=
    if n % 2 = 0 then word i
    else if any (i + 1) % 2 = 0 then word i ||| 3#32
    else
      let h : BitVec 16 := .ofNat 16 (any i)
      if h &&& 3#16 = 3#16 then h - 1#16 else h
  { left := list 1 4 encoded
    right := list 2 4 encoded
    assume := list 3 3 fun i =>
      if any i % 3 = 0 then .eq (reg i) (word (i + 1)) else .below (reg i) (word (i + 1))
    mayDiffer := list 4 6 reg }

/-- The bytes of this code in memory. The lowest byte of an instruction comes first. -/
def bytes (code : List Encoded) : ByteArray :=
  .mk <| Array.flatten <| .mk <| code.map fun
    | .word w => (Array.range 4).map fun i => UInt8.ofBitVec (w.extractLsb' (8 * i) 8)
    | .half h => (Array.range 2).map fun i => UInt8.ofBitVec (h.extractLsb' (8 * i) 8)

/-- Whether claims with 16-bit instructions mean what they say, in a list and in a binary file. -/
def sizes (dir : System.FilePath) : IO Result := do
  -- `c.beqz a0, .+6; addi a0, a0, 1; c.add a0, a1; ret`
  let code : List Encoded := [0xc119#16, 0x00150513#32, 0x952e#16, 0x00008067#32]
  IO.FS.writeBinFile (dir / "mixed.bin")
    (.mk #[0x19, 0xc1, 0x13, 0x05, 0x15, 0x00, 0x2e, 0x95, 0x67, 0x80, 0x00, 0x00])
  let listed ← read dir (compressed "['c119', '00150513', '952e', '00008067']")
  let binary ← read dir (compressed "'mixed.bin'")
  -- a word whose upper half looks like a `ret` is still one instruction
  let hidden ← read dir (compressed "['80828513']")
  let words ← read dir (compressed "['00008067']")
  let files ← (List.range 200).mapM fun n => do
    let c := anyClaim (2 * n + 1)
    if c.left.isEmpty then return check "" true
    IO.FS.writeBinFile (dir / "any.bin") (bytes c.left)
    let again ← read dir (compressed "'any.bin'")
    return check s!"the binary file of {repr c.left} is read as {repr again}"
      (again.toOption.map (·.left) == some c.left)
  return .all <| files ++ [
    check s!"a list of both sizes: {repr listed}" (listed.toOption.map (·.left) == some code),
    check s!"a binary file of both sizes: {repr binary}" (binary.toOption.map (·.left) == some code),
    check s!"a word with a `ret` in it: {repr hidden}"
      (hidden.toOption.map (·.left) == some [.word 0x80828513#32]),
    check s!"only 32-bit instructions: {repr words}"
      (words.toOption.map (·.left) == some [.word 0x00008067#32])]

/--
Whether a claim can come through a pipe, as in `matchmark show <(cat claim.json)`. Whoever opens this pipe a
second time waits for twenty seconds and gets something else than the claim.
-/
def fromPipe (dir : System.FilePath) : IO Result := do
  let file := dir / "piped.json"
  let pipe := dir / "pipe"
  IO.FS.writeFile file (render meaning₁)
  discard <| IO.Process.run { cmd := "mkfifo", args := #[pipe.toString] }
  let writer ← IO.Process.spawn {
    cmd := "sh"
    args := #["-c", "cat \"$0\" > \"$1\"; sleep 20; echo {} > \"$1\"", file.toString, pipe.toString]
    setsid := true }
  let understood ← readFrom pipe
  -- it has already ended if the pipe was opened twice
  discard writer.kill.toBaseIO
  discard writer.wait
  return check s!"a claim can come through a pipe: {repr understood}" (understood.toOption == some meaning₁)

/-! Claims with calls, in files of format 3. -/

/-- The compared function of `callsFile`. -/
def compared : String := "{'name': 'f', 'left': '0x1000', 'right': '0x2000', 'arguments': ['a0'], 'results': ['a0']}"

/-- A function that `callsFile` only names. -/
def only (name left right : String) : String :=
  s!"\{'name': '{name}', 'left': '{left}', 'right': '{right}', 'arguments': [], 'results': []}"

/-- `jal ra, .+8188; ret` -/
def calling (at_ : String) : String := s!"\{'at': '{at_}', 'code': ['7fd010ef', '00008067']}"

/-- A claim with calls, with some of its parts replaced, or with more after them. -/
def callsFile (function := compared) (left := s!"[{calling "0x1000"}]") (right := s!"[{calling "0x2000"}]")
    (calls := s!"[{only "g" "0x2ffc" "0x3ffc"}]") (processor := "'rv32i'") (more := "") : String :=
  s!"\{'format': 3, 'processor': {processor}, 'function': {function}, 'left': {left}, 'right': {right}, " ++
    s!"'calls': {calls}{more}}"

/-- The compared function with more in its description. -/
def with_ (more : String) : String := (compared.dropEnd 1).toString ++ ", " ++ more ++ "}"

/-- The compared function without one of its keys. -/
def without (entry : String) : String := compared.replace entry ""

/-- One part of memory, as the value of `memory`. -/
def onePart (fields : String) : String := with_ s!"'memory': [\{{fields}}]"

/-- Claim files of format 3 that are refused, and what the message says. -/
def refusedCalls : List (String × String) := [
  -- unknown keys
  (callsFile (more := ", 'assume': []"), "calls.json: unknown key 'assume'"),
  (callsFile (more := ", 'memory': []"), "unknown key 'memory'"),
  (callsFile (more := ", 'mayDiffer': []"), "unknown key 'mayDiffer'"),
  (callsFile (function := with_ "'mayDiffer': []"), "function: unknown key 'mayDiffer'"),
  (callsFile (left := "[{'at': '0x1000', 'code': ['00008067'], 'size': 4}]"), "left: entry 1: unknown key 'size'"),
  (callsFile (function := onePart "'name':'x','at':'a0','bytes':1,'access':'read','use':'read'"),
    "function: memory: entry 1: unknown key 'use'"),
  (callsFile (calls := "[{'calls': []}]"), "calls: entry 1: unknown key 'calls'"),
  (callsFile (function := compared) (more := ", 'calls': []"), "duplicate object key \"calls\""),
  -- missing keys
  ("{'format': 3}", "the key 'processor' is missing"),
  ("{'format': 3, 'processor': 'rv32i', 'left': [], 'right': [], 'calls': []}", "the key 'function' is missing"),
  (s!"\{'format': 3, 'processor': 'rv32i', 'function': {compared}, 'right': [], 'calls': []}",
    "the key 'left' is missing"),
  (s!"\{'format': 3, 'processor': 'rv32i', 'function': {compared}, 'left': [], 'calls': []}",
    "the key 'right' is missing"),
  (s!"\{'format': 3, 'processor': 'rv32i', 'function': {compared}, 'left': [], 'right': []}",
    "the key 'calls' is missing"),
  (callsFile (function := without "'name': 'f', "), "function: the key 'name' is missing"),
  (callsFile (function := without "'left': '0x1000', "), "function: the key 'left' is missing"),
  (callsFile (function := without "'right': '0x2000', "), "function: the key 'right' is missing"),
  (callsFile (function := without "'arguments': ['a0'], "), "function: the key 'arguments' is missing"),
  (callsFile (function := without ", 'results': ['a0']"), "function: the key 'results' is missing"),
  (callsFile (left := "[{'code': []}]"), "left: entry 1: the key 'at' is missing"),
  (callsFile (right := "[{'at': '0x2000'}]"), "right: entry 1: the key 'code' is missing"),
  (callsFile (function := onePart "'at':'a0','bytes':1,'access':'read'"), "entry 1: the key 'name' is missing"),
  (callsFile (function := onePart "'name':'x','bytes':1,'access':'read'"), "the key 'at' is missing"),
  (callsFile (function := onePart "'name':'x','at':'a0','access':'read'"), "the key 'bytes' is missing"),
  (callsFile (function := onePart "'name':'x','at':'a0','bytes':1"), "the key 'access' is missing"),
  -- values of the wrong kind
  (callsFile (function := "7"), "function: an object is needed here"),
  (callsFile (function := compared.replace "'f'" "7"), "function: name: a string is needed here"),
  (callsFile (function := compared.replace "'f'" "''"), "function: name: name must not be empty"),
  (callsFile (function := compared.replace "'0x1000'" "4096"), "function: left: a string is needed here"),
  (callsFile (function := compared.replace "'0x2000'" "'x'"), "function: right: 'x' is not a number"),
  (callsFile (function := compared.replace "['a0'], 'res" "'a0', 'res"), "function: arguments: a list is needed"),
  (callsFile (function := compared.replace "'results': ['a0']" "'results': [7]"),
    "function: results: entry 1: a string is needed here"),
  (callsFile (function := with_ "'mayRead': ['a9']"), "function: mayRead: entry 1: unknown register 'a9'"),
  (callsFile (function := with_ "'memory': {}"), "function: memory: a list is needed here"),
  (callsFile (function := with_ "'assume': {}"), "function: assume: a list is needed here"),
  (callsFile (function := with_ "'stack': '32'"), "function: stack: a whole number from 0 to 4294967295"),
  (callsFile (function := with_ "'stack': -1"), "function: stack: a whole number"),
  (callsFile (function := with_ "'stack': 4294967296"), "function: stack: a whole number"),
  (callsFile (function := with_ "'returns': 'false'"), "function: returns: true or false is needed"),
  (callsFile (left := "{}"), "left: a list is needed here"),
  (callsFile (right := "[7]"), "right: entry 1: an object is needed here"),
  (callsFile (left := "[{'at': 4096, 'code': []}]"), "left: entry 1: at: a string is needed here"),
  (callsFile (left := "[{'at': '0x1000', 'code': 7}]"), "left: entry 1: code: a list is needed here"),
  (callsFile (left := "[{'at': '0x1000', 'code': 'missing.bin'}]"), "left: entry 1: code: "),
  (callsFile (calls := "{}"), "calls: a list is needed here"),
  (callsFile (processor := "'armv6-m'"), "format 3 is not supported for armv6-m"),
  (callsFile (processor := "'other'"), "processor \"other\" is not supported"),
  -- parts of memory
  (callsFile (function := onePart "'name':'x','at':'a0','bytes':0,'access':'read'"),
    "function: memory: entry 1: bytes must be a whole number from 1"),
  (callsFile (calls := "[{'name': 'g', 'left': '0x2ffc', 'right': '0x3ffc', 'arguments': [], 'results': []," ++
    "'memory': [{'name':'x','at':'a0','bytes':0,'access':'read'}]}]"),
    "calls: entry 1: memory: entry 1: bytes must be a whole number from 1"),
  (callsFile (function := onePart "'name':'x','at':'a0','bytes':1,'access':'bad'"),
    "access must be read, write, fill or scratch"),
  (callsFile (function := onePart "'name':'x','at':'a0','bytes':4,'access':'read','holds':['1']"),
    "function: memory: entry 1: holds: a claim with calls cannot give the numbers in memory"),
  (callsFile (function := with_ ("'memory': [{'name':'x','at':'a0','bytes':1,'access':'read'}," ++
    "{'name':'x','at':'a1','bytes':1,'access':'read'}]")), "function: memory: entry 2: part name 'x' is used twice"),
  (callsFile (function := with_ "'assume': [{'apart': ['x', 'y']}]"), "function: assume: entry 1: unknown part 'x'"),
  -- the function that is compared
  (callsFile (function := with_ "'returns': false"),
    "function: returns: the function that is compared cannot be one that never returns"),
  (callsFile (function := compared.replace "0x1000" "0x1004"), "function: left: no piece of code begins at 0x00001004"),
  (callsFile (function := compared.replace "0x2000" "0x1000"),
    "function: right: no piece of code begins at 0x00001000"),
  (callsFile (function := compared.replace "0x2000" "0x2004"),
    "function: right: no piece of code begins at 0x00002004"),
  (callsFile (left := "[]"), "function: left: no piece of code begins"),
  -- pieces of code
  (callsFile (left := "[{'at': '0x1000', 'code': []}]"), "left: entry 1: a piece of code needs at least one"),
  (callsFile (left := s!"[{calling "0x1000"}, {calling "0x100a"}]"),
    "left: entry 2: at: the address 0x0000100a is not a multiple of four, as it has to be without 16-bit instructions"),
  (callsFile (right := s!"[{calling "0x2000"}, {calling "0x200a"}]") (processor := "'rv32im'"),
    "right: entry 2: at: the address 0x0000200a is not a multiple of four"),
  (callsFile (left := s!"[{calling "0x1000"}, {calling "0x1009"}]") (processor := "'rv32ic'"),
    "left: entry 2: at: the address 0x00001009 is not a multiple of two, as it has to be with 16-bit instructions"),
  (callsFile (right := s!"[{calling "0x2000"}, {calling "0x2009"}]") (processor := "'rv32imc'"),
    "right: entry 2: at: the address 0x00002009 is not a multiple of two"),
  -- where a named function begins
  (callsFile (calls := s!"[{only "g" "0x3002" "0x4000"}]"),
    "calls: entry 1: left: the address 0x00003002 is not a multiple of four"),
  (callsFile (calls := s!"[{only "g" "0x3000" "0x4002"}]") (processor := "'rv32im'"),
    "calls: entry 1: right: the address 0x00004002 is not a multiple of four"),
  (callsFile (calls := s!"[{only "g" "0x3001" "0x4000"}]") (processor := "'rv32ic'"),
    "calls: entry 1: left: the address 0x00003001 is not a multiple of two"),
  (callsFile (calls := s!"[{only "g" "0x3000" "0x4001"}]") (processor := "'rv32imc'"),
    "calls: entry 1: right: the address 0x00004001 is not a multiple of two"),
  (callsFile (right := s!"[{calling "0x2000"}, {calling "0x2006"}]") (processor := "'rv32ic'"),
    "right: entry 2: the code overlaps that of entry 1"),
  -- the second piece begins before the first and reaches into it
  (callsFile (left := s!"[{calling "0x1000"}, {calling "0x0ffa"}]") (processor := "'rv32ic'"),
    "left: entry 2: the code overlaps that of entry 1"),
  (callsFile (left := s!"[{calling "0x1000"}, {calling "0x1000"}]"), "left: entry 2: the code overlaps"),
  (callsFile (left := s!"[{calling "0x1000"}, {calling "0xfffffffc"}]"),
    "left: entry 2: the code goes past the last address"),
  -- named functions
  (callsFile (calls := s!"[{only "g" "0x3000" "0x4000"}, {only "g" "0x3004" "0x4004"}]"),
    "calls: entry 2: the name 'g' is used twice"),
  (callsFile (calls := s!"[{only "g" "0x3000" "0x4000"}, {only "h" "0x3000" "0x4004"}]"),
    "calls: entry 2: the left address 0x00003000 is used twice"),
  (callsFile (calls := s!"[{only "g" "0x3000" "0x4000"}, {only "h" "0x3004" "0x4000"}]"),
    "calls: entry 2: the right address 0x00004000 is used twice"),
  (callsFile (calls := s!"[{only "g" "0x1000" "0x4000"}]"),
    "calls: entry 1: 'g' begins inside of the left code of the claim, at 0x00001000"),
  (callsFile (calls := s!"[{only "g" "0x1006" "0x4000"}]") (processor := "'rv32ic'"),
    "'g' begins inside of the left code"),
  (callsFile (calls := s!"[{only "g" "0x3000" "0x2006"}]") (processor := "'rv32ic'"),
    "'g' begins inside of the right code of the claim, at 0x00002006")]

/-- A full claim: two pieces of code on each side, and two named functions with all that can be said. -/
def fullFile : String := "{'format': 3, 'processor': 'rv32imc',
  'function': {'name': 'f', 'left': '0x1000', 'right': '8192', 'arguments': ['a0-a1'], 'mayRead': ['a2'],
    'results': ['a0'], 'stack': 64, 'returns': true,
    'memory': [{'name': 'in', 'at': 'a0', 'bytes': 8, 'access': 'read'},
      {'name': 'out', 'at': 'a1', 'offset': -4, 'bytes': 4, 'access': 'write'}],
    'assume': [{'register': 'a0', 'multipleOf': 4}, {'apart': ['in', 'out']}, {'register': 'a2', 'below': '9'}]},
  'left': [{'at': '0x1000', 'code': ['ff010113', '7fd010ef', '00008067']},
    {'at': '0x100c', 'code': 'ret.bin'}],
  'right': [{'at': '0x2100', 'code': ['8082']}, {'at': '0x2000', 'code': ['02b50533', '7fd010ef', '8082']}],
  'calls': [
    {'name': 'g', 'left': '0x3000', 'right': '0x4000', 'arguments': ['a0'], 'results': ['a0', 'a1'], 'stack': 32,
      'memory': [{'name': 'value', 'at': 'a1', 'offset': '0x10', 'bytes': 4, 'access': 'fill'},
        {'name': 'more', 'at': 'sp', 'bytes': 8, 'access': 'scratch'}],
      'assume': [{'register': 'a0', 'equals': '1'}, {'register': 'a1', 'signed': 16}]},
    {'name': 'abort', 'left': '0x1010', 'right': '0x200a', 'arguments': [], 'results': [], 'returns': false}]}"

/-- What `fullFile` means. -/
def fullClaim : Calls.Claim where
  function := {
    name := "f", left := 0x1000#32, right := 0x2000#32, args := [10, 11], mayRead := [12], results := [10]
    memory := [⟨10, 0#32, 8, .read⟩, ⟨11, 0xfffffffc#32, 4, .write⟩]
    assume := [.multipleOf 10 4, .apart ⟨10, 0#32, 8, .read⟩ ⟨11, 0xfffffffc#32, 4, .read⟩, .below 12 9#32]
    stack := 64 }
  left := [⟨0x1000#32, [0xff010113#32, 0x7fd010ef#32, 0x00008067#32]⟩, ⟨0x100c#32, [0x00008067#32]⟩]
  right := [⟨0x2100#32, [0x8082#16]⟩, ⟨0x2000#32, [0x02b50533#32, 0x7fd010ef#32, 0x8082#16]⟩]
  calls := [
    { name := "g", left := 0x3000#32, right := 0x4000#32, args := [10], results := [10, 11], stack := 32
      memory := [⟨11, 0x10#32, 4, .fill⟩, ⟨2, 0#32, 8, .scratch⟩], assume := [.eq 10 1#32, .signed 11 16] },
    { name := "abort", left := 0x1010#32, right := 0x200a#32, args := [], results := [], returns := false }]

/-- What `matchmark show` prints for a claim with every way to get to another function. -/
def shownFile : String := "{'format': 3, 'processor': 'rv32ic',
  'function': {'name': 'f\\nLeft:', 'left': '0x1000', 'right': '0x2000', 'arguments': [], 'results': []},
  'left': [{'at': '0x1000', 'code': ['100000ef', '00a000ef', '7fd010ef', '00050763', '00a0006f', '2031', '00000013']},
    {'at': '0x1100', 'code': ['8082']}],
  'right': [{'at': '0x2000', 'code': ['00050463', '00008067']}],
  'calls': [{'name': 'g', 'left': '0x101a', 'right': '0x2008', 'arguments': ['a0'], 'mayRead': ['a1'], 'results': [],
    'memory': [{'name': 'x', 'at': 'a2', 'bytes': 1, 'access': 'write'}]}]}"

/-- Claims with calls: what is read, what is refused, and what is shown. -/
def calls (dir : System.FilePath) : IO Result := do
  let path := dir / "calls.json"
  let load (text : String) : IO (Except String Matchmark.ClaimFile.Asked) := do
    IO.FS.writeFile path (text.replace "'" "\"")
    return (← (Matchmark.ClaimFile.load path).toBaseIO).mapError toString
  let refusals ← refusedCalls.mapM fun (text, message) => do
    match ← load text with
    | .ok _ => return check s!"{text} is refused" false
    | .error e => return check s!"{text} is refused with '{message}', not with '{e}'" (e.contains message)
  let full := match ← load fullFile with
    | .ok (.calls c none) => check s!"the full claim is read as {repr c}" (c == fullClaim)
    | _ => check "the full claim is read" false
  -- right behind the code is not inside of it, and pieces may touch
  let next := match ← load (callsFile (left := s!"[{calling "0x1000"}, {calling "0x1008"}]")
      (calls := s!"[{only "g" "0x1010" "0x2008"}]")) with
    | .ok (.calls ..) => true
    | _ => false
  let none_ := match ← load (callsFile (calls := "[]")) with
    | .ok (.calls c _) => c.calls.isEmpty
    | _ => false
  let multiply := callsFile (right := s!"[{calling "0x2000"}, \{'at': '0x2008', 'code': ['00008067', '02b57533']}]")
  let lacks := match ← load multiply with
    | .ok (.calls _ (some reason)) => reason.startsWith
        "rv32i processors do not have instruction 2 of the right code at 0x00002008, 02b57533"
    | _ => false
  let has := match ← load (multiply.replace "rv32i" "rv32im") with
    | .ok (.calls _ none) => true
    | _ => false
  let oldKeys := [(file (more := ", 'calls': []"), "unknown key 'calls'"),
    (file (more := ", 'function': {}"), "unknown key 'function'"),
    (file (format := "2") (more := ", 'calls': []"), "unknown key 'calls'"),
    (file (format := "2") (more := ", 'memory':[{'name':'x','at':'a0','bytes':1,'access':'fill'}]"),
      "memory: entry 1: access must be read, write or scratch"),
    (file (format := "4"), "format 4 is not supported, only formats 1, 2 and 3")]
  let old ← oldKeys.mapM fun (text, message) => do
    match ← load text with
    | .ok _ => return check s!"{text} is refused" false
    | .error e => return check s!"{text} is refused with '{message}', not with '{e}'" (e.contains message)
  -- a claim with calls is written so that it is read again as the same claim, with names that JSON escapes
  let named := { fullClaim with function.name := "f \"q\" \\ \n\u0000\u0085\u2028é𝄞" }
  let again (c : Calls.Claim) : IO Bool := do
    IO.FS.writeFile path (ClaimFile.renderAny (.calls c))
    match ← (loadAny path).toBaseIO with
    | .ok ⟨.calls d, none⟩ => return c == d && (← IO.FS.readFile path) == ClaimFile.renderAny (.calls d)
    | _ => return false
  let written ← [fullClaim, named].allM again
  IO.FS.writeFile path (fullFile.replace "'" "\"")
  let readAny := match ← (loadAny path).toBaseIO with
    | .ok ⟨.calls c, none⟩ => c == fullClaim
    | _ => false
  let shownAs (text : String) : IO String := do
    let .ok asked ← load text | return "not read"
    return Matchmark.Show.asked asked
  let shown ← shownAs shownFile
  let expected := "Compared function: f?Left:: left at 0x00001000, right at 0x00002000
  reads: none
  may read: none
  returns something in: none
  memory: none
  at each call: none
  stack: 0 bytes below the stack pointer
Named function: g: left at 0x0000101a, right at 0x00002008
  reads: a0
  may read: a1
  returns something in: none
  memory: 1 byte from a2 (read and written)
  at each call: none
  stack: 0 bytes below the stack pointer
Left:
  0x00001000  100000ef  jal ra, 256  calls the code at 0x00001100
  0x00001004  00a000ef  jal ra, 10  calls 0x0000100e, where the claim has no code and no function
  0x00001008  7fd010ef  jal ra, 8188  calls 0x00003004, where the claim has no code and no function
  0x0000100c  00050763  beq a0, zero, 14  if taken, calls g (registers: a0; may read: a1; memory: 1 byte from a2 (read and written))
  0x00001010  00a0006f  j 10  calls g (registers: a0; may read: a1; memory: 1 byte from a2 (read and written))
  0x00001014  2031      jal ra, 12  calls 0x00001020, where the claim has no code and no function
  0x00001016  00000013  addi zero, zero, 0  then calls g (registers: a0; may read: a1; memory: 1 byte from a2 (read and written))
  0x00001100  8082      ret
Right:
  0x00002000  00050463  beq a0, zero, 8  if taken, calls g (registers: a0; may read: a1; memory: 1 byte from a2 (read and written))
  0x00002004  00008067  ret
"
  let fullShown ← shownAs fullFile
  let mentions := [
    "  reads: a0-a1\n  may read: a2\n  returns something in: a0\n",
    "  memory: 8 bytes from a0 (read), 4 bytes from a1 - 4 (read and written)\n",
    "  at each call: a0 a multiple of 4, no byte in both the 8 bytes from a0 and the 4 bytes from a1 - 4, " ++
      "a2 below 0x00000009 (unsigned)\n  stack: 64 bytes",
    "  memory: 4 bytes from a1 + 16 (written in full, not read), 8 bytes from sp (read, what is left there does " ++
      "not count)\n  at each call: a0 = 0x00000001, a1 from -32768 to 32767 (signed)\n",
    "  stack: 0 bytes below the stack pointer\n  never returns\nLeft:\n",
    "  0x0000100c  00008067  ret\nRight:\n  0x00002100  8082      ret\n  0x00002000  02b50533  mul a0, a0, a1\n"]
  return .all <| refusals ++ old ++ [
    full,
    check "a named function and a piece may begin right behind a piece" next,
    check "a claim with calls may name no function" none_,
    check "rv32i gets the reason against a multiplication in a claim with calls" lacks,
    check "rv32im has multiplications in a claim with calls" has,
    check "loadAny reads a claim with calls as one" readAny,
    check "a claim with calls is written so that it is read again as the same" written,
    check s!"a claim with calls is shown:\n{shown}" (shown.startsWith expected)] ++
    mentions.map (fun text => check s!"show prints {text}:\n{fullShown}" (fullShown.contains text))

/-- A variable of a claim file, with some of its values replaced, or with more behind them. -/
def variableText (name := "x") (left := "0x9000") (right := "0xa000") (bytes := "8") (kind := "data")
    (more := "") : String :=
  s!"\{'name': '{name}', 'left': '{left}', 'right': '{right}', 'bytes': {bytes}, 'kind': '{kind}'{more}}"

/-- `callsFile` with these variables. -/
def variablesFile (variables : List String) (function := compared)
    (calls := s!"[{only "g" "0x2ffc" "0x3ffc"}]") : String :=
  callsFile (function := function) (calls := calls) (more := s!", 'variables': [{", ".intercalate variables}]")

/-- Claim files about moved variables that are refused, and what the message says. -/
def refusedVariables : List (String × String) :=
  let one (text message : String) := (variablesFile [text], "variables: entry 1: " ++ message)
  let second (text message : String) :=
    (variablesFile [variableText, text], "variables: entry 2: " ++ message)
  let g (more : String) := s!"[\{'name': 'g', 'left': '0x2ffc', 'right': '0x3ffc', {more}}]"
  [
    one "{'name': 'x', 'left': '0x9000', 'right': '0xa000', 'kind': 'data'}" "the key 'bytes' is missing",
    one "{'left': '0x9000', 'right': '0xa000', 'bytes': 4, 'kind': 'data'}" "the key 'name' is missing",
    one "{'name': 'x', 'right': '0xa000', 'bytes': 4, 'kind': 'data'}" "the key 'left' is missing",
    one "{'name': 'x', 'left': '0x9000', 'bytes': 4, 'kind': 'data'}" "the key 'right' is missing",
    one "{'name': 'x', 'left': '0x9000', 'right': '0xa000', 'bytes': 4}" "the key 'kind' is missing",
    one (variableText (name := "")) "name: name must not be empty",
    one (variableText (bytes := "0")) "bytes: a whole number from 1 to 4294967296 is needed",
    one (variableText (bytes := "4294967297")) "bytes: a whole number from 1 to 4294967296 is needed",
    one (variableText (bytes := "'4'")) "bytes: a whole number from 1 to 4294967296 is needed",
    one (variableText (left := "0x100000000")) "left: ",
    one (variableText (left := "0xfffffffc")) "left: the 8 bytes go past the last address",
    one (variableText (right := "0xfffffff9")) "right: the 8 bytes go past the last address",
    one (variableText (kind := "text")) "kind: data, constant or code is needed",
    one (variableText (more := ", 'size': 4")) "unknown key 'size'",
    second (variableText (left := "0x9100") (right := "0xa100")) "name: entry 1 has the same name",
    second (variableText (name := "y") (left := "0x9007") (right := "0xa100"))
      "left: the variable shares a byte with entry 1",
    second (variableText (name := "y") (left := "0x9100") (right := "0x9ffd"))
      "right: the variable shares a byte with entry 1",
    second (variableText (name := "y") (left := "0x9100") (right := "0xa000") (kind := "code"))
      "right: the variable shares a byte with entry 1",
    one (variableText (left := "0x1004")) "left: the variable has a byte in the code of the claim, in entry 1",
    one (variableText (left := "0xffc") (kind := "code"))
      "left: the variable has a byte in the code of the claim, in entry 1",
    one (variableText (right := "0x2007") (kind := "constant"))
      "right: the variable has a byte in the code of the claim, in entry 1",
    one (variableText (left := "0x2ffc")) "left: entry 1 of 'calls' begins in this variable",
    one (variableText (right := "0x3ff8") (kind := "constant")) "right: entry 1 of 'calls' begins in this variable",
    one (variableText (kind := "code") (more := ", 'addresses': [0]")) "addresses: a variable of the kind code",
    one (variableText (more := ", 'addresses': [6]"))
      "addresses: entry 1: the 4 bytes from byte 6 do not fit into the 8 bytes",
    one (variableText (more := ", 'addresses': [-4]")) "addresses: entry 1: a whole number is needed",
    one (variableText (more := ", 'addresses': [0, 0]"))
      "addresses: entry 2: the word shares a byte with that of entry 1",
    one (variableText (more := ", 'addresses': [2, 4]"))
      "addresses: entry 2: the word shares a byte with that of entry 1",
    (variablesFile [] (function := with_ "'addressArgs': ['a1']"),
      "function: addressArgs: 'a1' is neither in 'arguments' nor in 'mayRead'"),
    (variablesFile [] (function := with_ "'addressResults': ['a1']"),
      "function: addressResults: 'a1' is not in 'results'"),
    (variablesFile [] (function := with_ "'addressArgs': ['b0']"), "function: addressArgs: entry 1: unknown register"),
    (variablesFile [] (calls := g "'arguments': [], 'results': [], 'addressArgs': ['a0']"),
      "calls: entry 1: addressArgs: 'a0' is neither"),
    (variablesFile [] (calls := g "'arguments': ['a0'], 'results': [], 'addressResults': ['a0']"),
      "calls: entry 1: addressResults: 'a0' is not in 'results'"),
    -- two descriptions of one function, which differ only in where the addresses are
    (variablesFile [] (calls := s!"[{only "g" "0x2ffc" "0x3ffc"}, {only "g" "0x2ffc" "0x3ffc"}]"),
      "calls: entry 2: the name 'g' is used twice"),
    (callsFile (more := ", 'gp': {'left': '0x9800'}"), "gp: the key 'right' is missing"),
    (callsFile (more := ", 'gp': {'right': '0x9800'}"), "gp: the key 'left' is missing"),
    (callsFile (more := ", 'gp': {'left': '0x9800', 'right': '0xa800', 'both': 1}"), "gp: unknown key 'both'"),
    (callsFile (more := ", 'gp': '0x9800'"), "gp: an object is needed here")]

/-! The claims of the hand proofs in `Tests/Variables.lean`, written as files. -/

/-- A claim file for a function `f` without named functions, with this code and these variables. -/
def handFile (left right : String) (variables : List String) (more := "") : String :=
  let function := "{'name': 'f', 'left': '0x1000', 'right': '0x2000'" ++
    (if more.isEmpty then ", 'arguments': [], 'results': []" else ", " ++ more) ++ "}"
  s!"\{'format': 3, 'processor': 'rv32i', 'function': {function}, " ++
    s!"'left': [\{'at': '0x1000', 'code': [{left}]}], 'right': [\{'at': '0x2000', 'code': [{right}]}], " ++
    s!"'calls': [], 'variables': [{", ".intercalate variables}]}"

def handVariable (name left right : String) (bytes := 4) : String :=
  s!"\{'name': '{name}', 'left': '{left}', 'right': '{right}', 'bytes': {bytes}, 'kind': 'data'}"

def handClaims : List (String × Matchmark.Variables.Claim) :=
  let x := handVariable "x" "0x9000" "0xa000"
  let y := handVariable "y" "0xa000" "0x9000"
  let number := "'arguments': [], 'results': ['a0']"
  let address := number ++ ", 'addressResults': ['a0']"
  let get := "'arguments': ['a0'], 'results': ['a0'], 'addressResults': ['a0']"
  let read := "'arguments': ['a0'], 'results': ['a0'], 'addressArgs': ['a0'], " ++
    "'memory': [{'name': 'p', 'at': 'a0', 'bytes': 1, 'access': 'read'}]"
  let addressLeft := "'00009537', '00008067'"
  let addressRight := "'0000a537', '00008067'"
  [
    (handFile "'000097b7', '0007a703', '00170713', '00e7a023', '00008067'"
      "'0000a7b7', '0007a703', '00170713', '00e7a023', '00008067'" [x], Tests.Variables.counter),
    (handFile "'0000a7b7', '0007a703', '000097b7', '00e7a023', '00008067'"
      "'000097b7', '0007a703', '0000a7b7', '00e7a023', '00008067'" [x, y], Tests.Variables.swapped),
    (handFile "'000097b7', '00878713', '0007a023', '00478793', 'fee79ce3', '00008067'"
      "'0000a7b7', '00878713', '0007a023', '00478793', 'fee79ce3', '00008067'"
      [handVariable "a" "0x9000" "0xa000" 8], Tests.Variables.loop),
    (handFile addressLeft addressRight [x] number, Tests.Variables.address Tests.Variables.fNumber),
    (handFile addressLeft addressRight [x] address, Tests.Variables.address Tests.Variables.fAddress),
    (handFile addressLeft addressRight [x] get, Tests.Variables.address Tests.Variables.fGet),
    (handFile "'00009537', '00450513', '00008067'" "'0000a537', '00450513', '00008067'" [x] address,
      Tests.Variables.pastEnd),
    (handFile "'0000a7b7', '0007a703', '000097b7', '00e7a023', '00008067'"
      "'0000a7b7', '0007a703', '000097b7', '00e7a023', '00008067'" [x, y], Tests.Variables.sameCode),
    (handFile "'000097b7', '0047c503', '00008067'" "'0000a7b7', '0087c503', '00008067'"
      [handVariable "x" "0x9000" "0xa004", handVariable "y" "0x9004" "0xa000", handVariable "z" "0x9008" "0xa008"]
      number, Tests.Variables.behind),
    (handFile "'0000a537', '000097b7', '40f50533', '00008067'" "'00009537', '0000a7b7', '40f50533', '00008067'"
      [x, y] number, Tests.Variables.distance),
    (handFile "'000097b7', '0000b737', '00f72023', '00008067'" "'0000a7b7', '0000c737', '00f72023', '00008067'"
      [x, handVariable "p" "0xb000" "0xc000"], Tests.Variables.stored),
    (handFile "'00054503', '00008067'" "'00054503', '00008067'" [x] read, Tests.Variables.readThrough),
    (handFile "'00000513', '00008067'" "'00000513', '00008067'" [x] address, Tests.Variables.null),
    (handFile "'ff010513', '00008067'" "'ff010513', '00008067'" [x] (address ++ ", 'stack': 16"),
      Tests.Variables.frame)]

/-- Claims about moved variables: what is read and written, and what is refused. -/
def variables (dir : System.FilePath) : IO Result := do
  let path := dir / "variables.json"
  let load (text : String) : IO (Except String Matchmark.ClaimFile.Asked) := do
    IO.FS.writeFile path text
    return (← (Matchmark.ClaimFile.load path).toBaseIO).mapError toString
  -- a claim is written, read again as the same claim, and written the same way
  let again (c : Matchmark.Variables.Claim) : IO Result := do
    let text := ClaimFile.renderVariables c
    let read ← load text
    return check s!"{text} is read as the claim that it was written from" <| match read with
      | .ok (.variables d none) => d == c && ClaimFile.renderVariables d == text
      | _ => false
  let written ← handClaims.mapM fun (text, claim) => do
    let text := text.replace "'" "\""
    let read ← load text
    let same := match read with
      | .ok (.variables d none) => d == claim
      | _ => false
    return Result.all [check s!"{text} is read as the claim of the hand proof" same, ← again claim]
  -- registers that hold an address, and `gp`, each of which alone makes the claim one about moved variables
  let base := Tests.Variables.counter
  let plain : Matchmark.Calls.Function :=
    { name := "g", left := 0x3000#32, right := 0x4000#32, args := [10#5], results := [10#5] }
  let g : Matchmark.Variables.Function := { toFunction := plain, addressArgs := [10#5], addressResults := [10#5] }
  let f : Matchmark.Variables.Function :=
    { base.function with args := [10#5, 11#5], addressArgs := [11#5] }
  let full : Matchmark.Variables.Claim :=
    { base with function := f, calls := [g], gp := some (0x9800#32, 0xa800#32) }
  let alone ← [full, { full with variables := [] }, { base with variables := [], gp := full.gp },
    { full with variables := [], gp := none }].mapM again
  let shown := Show.asked (.variables full none)
  let lines := ["gp: 0x00009800 on the left, 0x0000a800 on the right",
    "addresses at the call: a1\n  addresses at the return: none",
    "addresses at the call: a0\n  addresses at the return: a0",
    "gp: the same value on both sides"]
  let printed := [check s!"{shown} says where the addresses are" (lines.dropLast.all (shown.contains ·)),
    check "a claim without `gp` says so" ((Show.asked (.variables base none)).contains lines.getLast!)]
  -- files without the new fields
  let examples ← (← System.FilePath.readDir "examples").toList.mapM fun entry => do
    let claim := entry.path / "claim.json"
    unless ← claim.pathExists do return Result.all []
    return check s!"{claim} is a claim as before" <| match ← (Matchmark.ClaimFile.load claim).toBaseIO with
      | .ok (.variables ..) | .error _ => false
      | .ok _ => true
  -- the text of `fullClaim`, written before claims could say anything about moved variables
  let fullText ← IO.FS.readFile "Tests/data/calls-claim.json"
  let asBefore ← match ← load fullText with
    | .ok (.calls c none) => pure (c == fullClaim && ClaimFile.renderAny (.calls c) == fullText)
    | _ => pure false
  let refusals ← refusedVariables.mapM fun (text, message) => do
    let text := text.replace "'" "\""
    match ← load text with
    | .ok _ => return check s!"{text} is refused" false
    | .error e => return check s!"{text} is refused with '{message}', not with '{e}'" (e.contains message)
  -- every kind, the words with addresses and `gp` are read as what is written
  let written_ := variablesFile
    [variableText (more := ", 'addresses': [4, 0]"),
      variableText (name := "y") (left := "0x9100") (right := "0xa200") (kind := "constant"),
      variableText (name := "z") (left := "0x9300") (right := "0xa400") (bytes := "2") (kind := "code")]
  let gpText := (written_.dropEnd 1).toString ++ ", 'gp': {'left': '0x9800', 'right': '0xa800'}}"
  let kinds := match ← load (gpText.replace "'" "\"") with
    | .ok (.variables c none) => c.gp == some (0x9800#32, 0xa800#32) && c.variables == [
        { name := "x", left := 0x9000#32, right := 0xa000#32, size := 8, kind := .data, addresses := [4, 0] },
        { name := "y", left := 0x9100#32, right := 0xa200#32, size := 8, kind := .constant },
        { name := "z", left := 0x9300#32, right := 0xa400#32, size := 2, kind := .code }]
    | _ => false
  -- right behind each other, up to the last address, words side by side, code at a named function
  let edges ← [
    variablesFile [variableText, variableText (name := "y") (left := "0x9008") (right := "0x9ff8")],
    variablesFile [variableText (left := "0xfffffff8") (more := ", 'addresses': [4, 0]")],
    variablesFile [variableText (left := "0x2ffc") (right := "0x3ffc") (kind := "code")],
    variablesFile [variableText (left := "0x1008") (right := "0x1ff8")],
    variablesFile [] (function := with_ "'mayRead': ['a1'], 'addressArgs': ['a0-a1'], 'addressResults': ['a0']")
  ].mapM fun text => do
    let text := text.replace "'" "\""
    let read ← load text
    return check s!"{text} is read" read.toOption.isSome
  -- a name with a line break, an escape character and U+202E cannot start a line or reorder text
  let hostile := "v\\nFAKE\\u001b\\u202e"
  let harmless (s : String) := s.all fun c => c != '\x1b' && c != '\u202e'
  let quoted (text : String) := text.replace "'" "\""
  let printedName ← match ← load (quoted (variablesFile [variableText (name := hostile)])) with
    | .ok (.variables c _) =>
      let shown := Show.asked (.variables c none)
      pure (check s!"{shown} has the name without control characters"
        (harmless shown && shown.contains "Variable: v?FAKE??: left at"))
    | _ => pure (check "a variable can have any name" false)
  let refusedNames ← [
    variablesFile [] (calls := s!"[{only hostile "0x2ffc" "0x3ffc"}, {only hostile "0x2ff0" "0x3ff0"}]"),
    variablesFile [] (calls := s!"[{only hostile "0x1004" "0x3ffc"}]")
  ].mapM fun text => do
    match ← load (quoted text) with
    | .ok _ => return check s!"{text} is refused" false
    | .error e =>
      let clean := harmless e && !e.contains '\n' && e.contains "v?FAKE??"
      return check s!"the message has the name without control characters: {e.quote}" clean
  return .all <| written ++ alone ++ printed ++ refusals ++ edges ++ check s!"{gpText} is read as it is written" kinds ::
    printedName :: refusedNames ++ examples ++ [
    check "a claim with calls is read and written as before" (asBefore && ClaimFile.renderCalls fullClaim == fullText)]

def suite : Suite where
  name := "claim files"
  run _ := IO.FS.withTempDir fun dir => do
    IO.FS.writeBinFile (dir / "ret.bin") (.mk #[0x67, 0x80, 0x00, 0x00])
    IO.FS.writeBinFile (dir / "empty.bin") .empty
    IO.FS.writeBinFile (dir / "odd.bin") (.mk #[0x67, 0x80, 0x00])
    IO.FS.writeBinFile (dir / "mul.bin") (.mk #[0x33, 0x05, 0xb5, 0x02])
    IO.FS.writeBinFile (dir / "short.bin") (.mk #[0x82, 0x80])
    -- `c.nop` and the lower half of a word
    IO.FS.writeBinFile (dir / "cut.bin") (.mk #[0x01, 0x00, 0x13, 0x05])
    let understood ← read dir example₁
    let extended ← (List.range 8).mapM fun funct3 => do
      let w : Word := .ofNat 32 (0x02b50533 + funct3 * 4096)
      let c : Claim := { left := [0x00b50533#32, w], right := [0x00008067#32], assume := [], mayDiffer := [] }
      let text := render c
      return .all [
        check s!"{w.toHex} is read for rv32im" ((← read dir text).toOption == some c),
        check s!"{w.toHex} on the right is read for rv32im" <|
          (← read dir (render { c with left := c.right, right := c.left })).toOption ==
            some { c with left := c.right, right := c.left },
        check s!"{w.toHex} gets no verdict for rv32i" <|
          match ← read dir (text.replace "rv32im" "rv32i") with
          | .error e => e.contains s!"no verdict: rv32i processors do not have instruction 2 of the left code, {w.toHex}"
          | .ok _ => false]
    -- a claim that needs neither multiplications nor 16-bit instructions is the same claim for all four processors
    let plain := (← read dir file).toOption
    let sameForAll := plain.isSome && (plain.all fun c => (render c).contains "\"processor\": \"rv32i\",") &&
      (← ["'rv32im'", "'rv32ic'", "'rv32imc'"].allM fun processor =>
        return (← read dir (file (processor := processor))).toOption == plain)
    -- `mul a0, a0, a1` and a 16-bit `ret` need both
    let mix : Claim := { left := [0x02b50533#32, 0x8082#16], right := [0x00008067#32], assume := [], mayDiffer := [] }
    let mixText := render mix
    let mixRead := mixText.contains "\"processor\": \"rv32imc\"," && (← read dir mixText).toOption == some mix
    let mixFor (processor message : String) : IO Result := do
      let result ← read dir (mixText.replace "rv32imc" processor)
      return check s!"a claim that needs rv32imc is refused for {processor} with '{message}', not {repr result}" <|
        match result with
        | .error e => e.contains message
        | .ok _ => false
    let refusals ← refused.mapM fun (text, message) => do
      match ← read dir text with
      | .ok c => return check s!"{text} is refused, not read as {repr c}" false
      | .error e => return check s!"{text} is refused with '{message}', not with '{e}'" (e.contains message)
    let namesFile := match ← read dir "[]" with
      | .error e => e.contains "claim.json: "
      | .ok _ => false
    let roundTrips ← (List.range 400).mapM fun n => do
      let c := anyClaim n
      let again ← read dir (render c)
      return check s!"claim {n} is the same after writing and reading it" (again.toOption == some c)
    let memoryFile (more : String) := file (format := "2") (more := more)
    let memoryText := ", 'memory': [{'name':'a', 'at':'a0', 'bytes':4, 'access':'write', 'offset':-4}, {'name':'b', 'at':'a1', 'bytes':4, 'access':'read', 'offset':'0x20000000'}], 'assume': [{'register':'a0', 'multipleOf':4}, {'apart':['a','b']}]"
    let memoryClaim ← read dir (memoryFile memoryText)
    let expectedMemory : Claim := ⟨[0x00008067#32], [0x00008067#32],
      [.multipleOf 10#5 4, .apart ⟨10#5, 0xfffffffc#32, 4, .write⟩ ⟨11#5, 0x20000000#32, 4, .read⟩],
      [], [⟨10#5, 0xfffffffc#32, 4, .write⟩, ⟨11#5, 0x20000000#32, 4, .read⟩], []⟩
    let memoryErrors : List (String × String) := [
      (", 'memory':[{'name':'x','at':'a0','bytes':0,'access':'read'}]", "bytes"),
      (", 'memory':[{'name':'','at':'a0','bytes':1,'access':'read'}]", "name"),
      (", 'memory':[{'name':'x','at':'a0','bytes':1,'access':'bad'}]", "access"),
      (", 'memory':[{'name':'x','at':'a0','bytes':1,'access':'read'},{'name':'x','at':'a1','bytes':1,'access':'read'}]", "memory: entry 2"),
      (", 'memory':[{'name':'valid','at':'a0','bytes':1,'access':'read'}], 'assume':[{'apart':['missing','valid']}]", "unknown part"),
      (", 'assume':[{'register':'a0','multipleOf':3}]", "power of two"),
      (", 'assume':[{'multipleOf':4}]", "the key 'register' is missing"),
      (", 'assume':[{'register':'a0','multipleOf':4,'equals':'0'}]", "exactly one of"),
      (", 'assume':[{'register':'a0','multipleOf':4,'below':'8'}]", "exactly one of"),
      (", 'assume':[{'register':'a0','signed':7}]", "signed must be 8 or 16"),
      (", 'assume':[{'register':'a0','signed':0}]", "signed must be 8 or 16"),
      (", 'assume':[{'register':'a0','signed':32}]", "signed must be 8 or 16"),
      (", 'assume':[{'register':'a0','signed':-8}]", "signed must be 8 or 16"),
      (", 'assume':[{'register':'a0','signed':'8'}]", "signed must be 8 or 16"),
      (", 'assume':[{'register':'a0','signed':true}]", "signed must be 8 or 16"),
      (", 'assume':[{'signed':8}]", "the key 'register' is missing"),
      (", 'assume':[{'register':8,'signed':8}]", "a string is needed here"),
      (", 'assume':[{'register':'a0','signed':8,'equals':'0'}]", "exactly one of equals, below, multipleOf, signed or apart"),
      (", 'assume':[{'register':'a0','signed':8,'below':'8'}]", "exactly one of"),
      (", 'assume':[{'register':'a0','signed':8,'multipleOf':4}]", "exactly one of"),
      (", 'assume':[{'register':'a0','signed':8,'apart':['x','y']}]", "exactly one of"),
      (", 'memory':[{'name':'x','at':'a0','bytes':1,'access':'read'},{'name':'y','at':'a0','bytes':1,'access':'read'}], 'assume':[{'apart':['x','y']}]", "apart from itself"),
      (", 'assume':[{'apart':['x']}]", "exactly two"),
      (", 'memory':[{'name':'x','at':'a0','bytes':1,'access':'read'}], 'assume':[{'apart':['x','x']}]", "apart from itself"),
      (", 'memory':[{'name':'x','at':'a0','bytes':1,'access':'read','offset':-2147483649}]", "offset"),
      (", 'memory':[{'name':'x','at':'a0','bytes':1,'access':'read','offset':4294967296}]", "offset")]
    let memoryRefusals ← memoryErrors.mapM fun (extra, message) => do
      let result ← read dir (memoryFile extra)
      return check s!"memory error {extra} mentions {message}" <| match result with
        | .error e => e.contains message
        | .ok _ => false
    let limitsText := ", 'memory':[{'name':'low','at':'x0','bytes':4294967296,'access':'read','offset':-2147483648},{'name':'high','at':'x0','bytes':1,'access':'write','offset':4294967295}]"
    let limits ← read dir (memoryFile limitsText)
    let limitsCorrect := match limits with
      | .ok c => c.memory == [⟨0#5, 0x80000000#32, 4294967296, .read⟩, ⟨0#5, 0xffffffff#32, 1, .write⟩]
      | .error _ => false
    let signedRead ← read dir (memoryFile
      ", 'assume':[{'register':'a0','signed':8},{'register':'x11','signed':16}]")
    let signedClaim : Claim :=
      ⟨[0x00008067#32], [0x00008067#32], [.signed 10#5 8, .signed 11#5 16], [], [], []⟩
    let signedAgain ← read dir (render signedClaim)
    let unlisted := { expectedMemory with assume := [.apart ⟨3#5, 0#32, 1, .read⟩ ⟨4#5, 0#32, 1, .read⟩] }
    let missingPart ← read dir (render unlisted)
    let missingPartRejected := match missingPart with | .error e => e.contains "unknown part" | .ok _ => false
    let memoryRoundTrips ← (List.range 400).mapM fun n => do
      let a : Part := ⟨.ofNat 5 n, .ofNat 32 (hash n).toNat, n % 100 + 1, .write⟩
      let b : Part := ⟨.ofNat 5 (n + 1), .ofNat 32 (hash (n+1)).toNat, n % 31 + 1, .scratch⟩
      let c := { anyClaim n with memory := [a, b], assume := [.multipleOf a.reg (2 ^ (n % 32)), .apart a b] }
      let again ← read dir (render c)
      return check s!"memory claim {n} round trips" (again.toOption == some c)
    -- parts that hold given numbers, written as words and read back as bytes
    let holdsRoundTrips ← (List.range 200).mapM fun n => do
      let a : Part := ⟨.ofNat 5 n, .ofNat 32 (hash n).toNat, 4 * (n % 9 + 1), .read⟩
      let b : Part := ⟨.ofNat 5 (n + 3), .ofNat 32 (hash (n + 1)).toNat, 4 * (n % 5 + 1), .write⟩
      let bytes (p : Part) (salt : Nat) := (List.range p.size).map fun i => BitVec.ofNat 8 (hash (n, salt, i)).toNat
      let known := [⟨a.reg, a.offset, bytes a 0⟩] ++ if n % 2 = 0 then [⟨b.reg, b.offset, bytes b 1⟩] else []
      let c := { anyClaim n with memory := [a, b], known }
      let again ← read dir (render c)
      return check s!"claim {n} with given numbers round trips" (again.toOption == some c)
    let tableClaim := file (format := "2") (more :=
      ", 'memory': [{'name': 't', 'at': 'a0', 'bytes': 8, 'access': 'read', 'holds': ['0x04030201', '5']}]")
    let tableRead ← read dir tableClaim
    let tableBytes : List (BitVec 8) := [1, 2, 3, 4, 5, 0, 0, 0]
    let tableExpected : Claim := ⟨[0x00008067#32], [0x00008067#32], [], [], [⟨10#5, 0#32, 8, .read⟩],
      [⟨10#5, 0#32, tableBytes⟩]⟩
    -- a file of numbers is found beside the claim file, not where the program runs
    IO.FS.createDirAll (dir / "beside")
    IO.FS.writeBinFile (dir / "beside" / "table.bin") (.mk #[1, 2, 3, 4, 5, 0, 0, 0])
    IO.FS.writeFile (dir / "beside" / "claim.json") <| (tableClaim.replace "['0x04030201', '5']"
      "{'file': 'table.bin'}").replace "'" "\""
    let tableFromFile ← readFrom (dir / "beside" / "claim.json")
    let holdsPart (holds : String) (bytes := "8") :=
      file (format := "2") (more := s!", 'memory': [\{'name': 't', 'at': 'a0', 'bytes': {bytes}, 'access': 'read', " ++
        s!"'holds': {holds}}]")
    let holdsErrors : List (String × String) := [
      (holdsPart "['1']", "memory: part 't': holds: the numbers have 4 bytes, and the part has 8; they have to fill it exactly"),
      (holdsPart "['1', '2', '3']", "the numbers have 12 bytes, and the part has 8"),
      (holdsPart "['1', '2']" (bytes := "6"), "the numbers have 8 bytes, and the part has 6"),
      (holdsPart "{'file': 'six.bin'}" (bytes := "6"), "the part has 6 bytes, which are not a whole number of words"),
      (holdsPart "{'file': 'ret.bin'}", "the numbers have 4 bytes, and the part has 8"),
      (holdsPart "{'file': 'missing.bin'}", "holds: 'missing.bin': "),
      (holdsPart "{'file': 'ret.bin', 'more': 1}", "unknown key 'more'"),
      (holdsPart "{}", "the key 'file' is missing"),
      (holdsPart "{'file': 4}", "file: a string is needed here"),
      (holdsPart "'1'", "a list of words or {\"file\": ...} is needed here"),
      (holdsPart "['1', 'x']", "holds: entry 2"),
      (file (format := "1") (more := ", 'memory': [{'name': 't', 'at': 'a0', 'bytes': 4, 'access': 'read', 'holds': ['1']}]"),
        "memory")]
    IO.FS.writeBinFile (dir / "six.bin") (.mk #[1, 2, 3, 4, 5, 6])
    let holdsRefusals ← holdsErrors.mapM fun (text, message) => do
      match ← read dir text with
      | .ok c => return check s!"{text} is refused, not read as {repr c}" false
      | .error e => return check s!"{text} is refused with '{message}', not with '{e}'" (e.contains message)
    -- numbers that fit no part cannot be written so that they are read again
    let stray := render { tableExpected with memory := [] }
    let strayRefused := (← read dir stray).toOption.isNone
    -- `mul a0, a0, a1` between `lw a0, 0(a0)` and `ret`
    let both := { expectedMemory with left := [0x00052503#32, 0x02b50533#32, 0x00008067#32] }
    let bothText := render both
    let memoryAndProduct := bothText.contains "\"format\": 2," && bothText.contains "\"processor\": \"rv32im\"," &&
      (← read dir bothText).toOption == some both
    let memoryNoProduct := match ← read dir (bothText.replace "rv32im" "rv32i") with
      | .error e => e.contains "no verdict: rv32i processors do not have instruction 2 of the left code, 02b50533"
      | .ok _ => false
    let oldMemory ← read dir (file (more := ", 'memory': []"))
    let oldMemoryRejected := match oldMemory with | .error e => e.contains "unknown key 'memory'" | .ok _ => false
    let registers := (List.range 32).map fun i =>
      let r : Reg := .ofNat 5 i
      check s!"register {i} has two names" <|
        (register (regName r)).toOption == some r && (register s!"x{i}").toOption == some r
    let armFile := dir / "arm.json"
    IO.FS.writeFile armFile <| "{\"format\":1,\"processor\":\"armv6-m\",\"left\":[\"4008\",\"4770\"],\"right\":\"arm.bin\",\"assume\":[{\"register\":\"lr\",\"bit\":0,\"equals\":1},{\"flag\":\"C\",\"equals\":0}],\"mayDiffer\":[\"r2-r3\",\"sp\"],\"compareFlags\":true}"
    IO.FS.writeBinFile (dir / "arm.bin") (.mk #[0x70, 0x47])
    let arm := (← Matchmark.ClaimFile.loadAny armFile).claim
    let armCorrect := match arm with
      | .armv6m c => c.left == [0x4008#16, 0x4770#16] && c.right == [0x4770#16] &&
          c.assume == [.bit ⟨14, by decide⟩ ⟨0, by decide⟩ true, .flag .c false] &&
          c.mayDiffer == [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨13, by decide⟩] && c.compareFlags
      | _ => false
    IO.FS.writeFile armFile (Matchmark.ClaimFile.renderAny arm)
    let again := (← Matchmark.ClaimFile.loadAny armFile).claim
    let armRoundTrip := match arm, again with
      | .armv6m c, .armv6m d => c == d
      | _, _ => false
    let badArm := ["00004770", "477", "0x4770"]
    let badWords := badArm.all fun w => (Matchmark.ClaimFile.halfword w).toOption.isNone
    let badRegs := ["a0", "pc", "r15", "R0", "fp"]
    let badRegisters := badRegs.all fun r => (Matchmark.ClaimFile.armRegister r).toOption.isNone
    let flagN := Matchmark.ClaimFile.armCondition (Lean.Json.mkObj [("flag", .str "N"), ("equals", Lean.toJson (1 : Nat))])
    let flagV := Matchmark.ClaimFile.armCondition (Lean.Json.mkObj [("flag", .str "V"), ("equals", Lean.toJson (1 : Nat))])
    IO.FS.writeFile armFile "{\"format\":1,\"processor\":\"armv6-m\",\"left\":[],\"right\":[]}"
    let minimal := (← Matchmark.ClaimFile.loadAny armFile).claim
    let minimalCorrect := match minimal with
      | .armv6m c => c.assume.isEmpty && c.mayDiffer.isEmpty && !c.compareFlags && !c.align
      | _ => false
    let minimalText := Matchmark.ClaimFile.renderAny minimal
    IO.FS.writeFile armFile "{\"format\":1,\"processor\":\"armv6-m\",\"left\":[],\"right\":[],\"align\":4}"
    let aligned := (← Matchmark.ClaimFile.loadAny armFile).claim
    let alignedText := Matchmark.ClaimFile.renderAny aligned
    let alignRead := match aligned with
      | .armv6m c => c.align
      | _ => false
    let armErrors : List (String × String) := [
      ("\"left\":[\"12345678\"]", "four hexadecimal digits"),
      ("\"left\":[\"123\"]", "four hexadecimal digits"),
      ("\"left\":[\"0x4770\"]", "four hexadecimal digits"),
      ("\"left\":\"odd.bin\"", "whole number of halfwords"),
      ("\"mayDiffer\":[\"pc\"]", "program counter"),
      ("\"mayDiffer\":[\"r15\"]", "program counter"),
      ("\"mayDiffer\":[\"r3-r2\"]", "runs backwards"),
      ("\"assume\":[{\"register\":\"r0\",\"bit\":32,\"equals\":1}]", "0 to 31"),
      ("\"assume\":[{\"register\":\"r0\",\"bit\":-1,\"equals\":1}]", "0 to 31"),
      ("\"assume\":[{\"register\":\"r0\",\"bit\":0.5,\"equals\":1}]", "0 to 31"),
      ("\"assume\":[{\"register\":\"r0\",\"bit\":\"0\",\"equals\":1}]", "0 to 31"),
      ("\"assume\":[{\"register\":\"r0\",\"bit\":0,\"equals\":2}]", "number 0 or 1"),
      ("\"assume\":[{\"register\":\"r0\",\"bit\":0,\"equals\":\"1\"}]", "number 0 or 1"),
      ("\"assume\":[{\"register\":\"r0\",\"equals\":1}]", "string"),
      ("\"assume\":[{\"register\":\"r0\",\"bit\":0,\"below\":\"1\"}]", "condition needs"),
      ("\"assume\":[{\"register\":\"r0\",\"flag\":\"C\",\"equals\":1}]", "condition needs"),
      ("\"assume\":[{\"flag\":\"c\",\"equals\":1}]", "unknown flag"),
      ("\"compareFlags\":\"true\"", "true or false"),
      ("\"compareFlags\":1", "true or false"),
      ("\"align\":8", "the only value is the number 4"),
      ("\"align\":2", "the only value is the number 4"),
      ("\"align\":\"4\"", "the only value is the number 4"),
      ("\"align\":true", "the only value is the number 4"),
      ("\"align\":4.0", "the only value is the number 4")]
    let armRefusals ← armErrors.mapM fun (part, message) => do
      let left := if part.startsWith "\"left\"" then "" else "\"left\":[],"
      IO.FS.writeFile armFile s!"\{\"format\":1,\"processor\":\"armv6-m\",{left}\"right\":[],{part}}"
      let result ← (Matchmark.ClaimFile.loadAny armFile).toBaseIO
      return check s!"Arm error {part} says {message}" <| match result with
        | .error e => e.toString.contains message
        | .ok _ => false
    let generated ← (List.range 200).mapM fun n => do
      let r : Armv6M.Reg := ⟨n % 15, Nat.mod_lt _ (by decide)⟩
      let bit : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
      let c : Armv6M.Claim := ⟨[.ofNat 16 (hash n).toNat], [0x4770#16],
        [.eq r (.ofNat 32 (n * 17)), .below r (.ofNat 32 n), .bit r bit (n % 2 == 0),
          .flag (if n % 2 == 0 then .n else .v) (n % 3 == 0)], [r], n % 2 == 0, n % 3 == 0⟩
      IO.FS.writeFile armFile (Matchmark.ClaimFile.renderArm c)
      let actual := (← Matchmark.ClaimFile.loadAny armFile).claim
      return check s!"Arm claim {n} round trips" <| match actual with
        | .armv6m d => c == d
        | _ => false
    -- Windows has no mkfifo; its named pipes have a different interface.
    let pipe ← if System.Platform.isWindows then pure (check "named pipes need mkfifo" true) else fromPipe dir
    return .all <| [
      ← calls dir,
      ← variables dir,
      check "offset and size limits are accepted" limitsCorrect,
      check "rendered unlisted parts are rejected" missingPartRejected,
      check "format 1 rejects memory" oldMemoryRejected,
      check "format 2 understands memory and conditions" (memoryClaim.toOption == some expectedMemory),
      check "format 2 reads signed ranges" (signedRead.toOption == some signedClaim),
      check "signed ranges are written in format 2" (signedAgain.toOption == some signedClaim &&
        (render signedClaim).contains "\"format\": 2"),
      check "Arm flag N is N" (flagN.toOption == some (.flag .n true)),
      check "Arm flag V is V" (flagV.toOption == some (.flag .v true)),
      check "Arm optional fields add no assumptions" minimalCorrect,
      check "Arm align 4 is read" alignRead,
      check s!"Arm align is written only when set:\n{alignedText}" <|
        alignedText.contains "\"align\": 4" && !minimalText.contains "align",
      check "Arm claim round trips" armRoundTrip,
      check "Arm invalid words and register names are refused" (badWords && badRegisters),
      check "Arm claim includes exactly the conditions and reads little-endian halfwords" armCorrect,
      check s!"the example is understood: {repr understood.toOption}"
        (understood.toOption == some meaning₁),
      check "an error names the file" namesFile,
      pipe,
      ← sizes dir,
      check "no register name is given twice" (names.eraseDups.length == 32)] ++
      [check "a claim with neither multiplications nor 16-bit instructions is the same for all processors" sameForAll,
        check s!"a claim with both is read for rv32imc: {mixText}" mixRead,
        ← mixFor "rv32ic" "no verdict: rv32ic processors do not have instruction 1 of the left code, 02b50533",
        ← mixFor "rv32im" "left: entry 2: '8082' is not an instruction word of eight hexadecimal digits",
        check "a claim with memory and a multiplication is read for rv32im" memoryAndProduct,
        check "a claim with memory and a multiplication gets no verdict for rv32i" memoryNoProduct] ++
      [check s!"a part's numbers are read as words, lowest byte first: {repr tableRead}"
          (tableRead.toOption == some tableExpected),
        check s!"a part's numbers are read from a file beside the claim file: {repr tableFromFile}"
          (tableFromFile.toOption == some tableExpected),
        check "a claim without holds renders without it" (!(render expectedMemory).contains "holds"),
        check s!"numbers that fit no part are not read again: {stray}" strayRefused] ++
      registers ++ refusals ++ extended ++ roundTrips ++ memoryRefusals ++ memoryRoundTrips ++ armRefusals ++
      generated ++ holdsRoundTrips ++ holdsRefusals

end Tests.ClaimFile
