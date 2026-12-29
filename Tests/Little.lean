/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Tests.Samples

/-!
Checks what the command says below `equivalent` about code that it says little about: instructions that no
trial run got to, and code that writes nothing that is compared.
-/

namespace Tests.Little

open Matchmark Matchmark.Prove Matchmark.Cli Samples
open Matchmark.RV32 (Encoded)

/-- `beqz a0, 8`, which skips one instruction if `a0` is zero -/
private def beqz : BitVec 32 := 0x00050463#32
/-- `bnez a0, 8` -/
private def bnez : BitVec 32 := 0x00051463#32
/-- `addi a0, a0, 1` and `addi a0, a0, 2` -/
private def one : BitVec 32 := 0x00150513#32
private def two : BitVec 32 := 0x00250513#32
private def back : BitVec 32 := 0x00008067#32
private def zero : Cond := .eq 10#5 0#32

/-- A claim with code as it is, without a `ret` added. -/
private def whole (left right : List Encoded) (assume : List Cond := []) (mayDiffer : List RV32.Reg := []) :
    Challenge.AnyClaim :=
  .rv32 { left, right, assume, mayDiffer }

/-- A claim whose code loads four bytes at `a2` unless `a0` is zero. -/
private def loads (assume : List Cond) : Challenge.AnyClaim :=
  .rv32 { left := [beqz, 0x00062583#32, back], right := [beqz, 0x00062583#32, back], assume, mayDiffer := [],
          memory := [⟨12#5, 0#32, 4, .read⟩] }

private def arm (left right : List (BitVec 16)) (mayDiffer : List Armv6M.Reg := []) (compareFlags := false) :
    Challenge.AnyClaim :=
  .armv6m { left, right, assume := [.bit 14 0 true], mayDiffer, compareFlags }

/-- An Arm claim whose code starts at a multiple of four, so that it can load words behind it. -/
private def constant (left right : List (BitVec 16)) : Challenge.AnyClaim :=
  .armv6m { left, right, assume := [.bit 14 0 true], mayDiffer := [], compareFlags := false, align := true }

/-- Claims, and the instructions of each side that no trial run gets to. -/
private def unreached : List (String × Challenge.AnyClaim × List Nat × List Nat) := [
  ("a condition shuts out the way on", whole [beqz, one, back] [beqz, two, back] [zero], [2], [2]),
  ("a condition shuts out the branch on the left", whole [bnez, back, one, back] [back] [zero], [3, 4], []),
  ("a condition shuts out the branch on the right", whole [back] [bnez, back, one, back] [zero], [], [3, 4]),
  ("both ways of a branch count", whole [beqz, one, back] [beqz, one, back], [], []),
  ("a jump passes over an instruction", whole [0x0080006f#32, one, back] [back], [2], []),
  ("code behind a `ret`", whole [one, back, one, one] [one, back], [3, 4], []),
  ("a loop", whole [0x00200293#32, 0xfff28293#32, 0xfe029ee3#32, back] [back], [], []),
  ("a condition shuts out a load", loads [zero], [2], [2]),
  ("a load that is reached", loads [], [], []),
  ("Arm code behind `bx lr`", arm [0x1840, 0x4770, 0x1840, 0x1840] [0x1840, 0x4770], [3, 4], []),
  ("Arm code behind `bx lr` on the right", arm [0x1840, 0x4770] [0x1840, 0x4770, 0x1840], [], [3]),
  ("Arm code that is reached", arm [0x1840, 0x4770] [0x1808, 0x4770], [], []),
  -- `ldr r0, [pc, #0]`, `bx lr` and the word that is loaded, which is no instruction
  ("a word behind the code", constant [0x4800, 0x4770, 0x0001, 0x0000] [0x4800, 0x4770, 0x0001, 0x0000], [], []),
  ("code between `bx lr` and a word", constant [0x4801, 0x4770, 0x1840, 0x4770, 0x0001, 0x0000] [0x4770],
    [3, 4], []),
  -- `bx lr`, padding, and the word
  ("padding before a word", constant [0x4801, 0x1840, 0x4770, 0x0000, 0x0001, 0x0000]
    [0x4801, 0x1840, 0x4770, 0x0000, 0x0001, 0x0000], [], []),
  ("Arm code that a jump passes over", arm [0xe000, 0x1840, 0x4770] [0x4770], [2], []),
  ("both ways of an Arm branch", arm [0x2800, 0xd000, 0x1840, 0x4770] [0x4770], [], []),
  -- `movs r0, #0` and `beq`, and `movs r1, #1` and `beq`: the branch goes one way only
  ("an Arm branch that is always taken", arm [0x2000, 0xd000, 0x1840, 0x4770] [0x2101, 0xd000, 0x4770, 0x4770],
    [3], [4]),
  ("an Arm loop", arm [0x2003, 0x3801, 0xd1fd, 0x4770] [0x4770], [], []),
  ("Arm code behind `bx r3`", arm [0x4718, 0x1840] [0x4718], [2], []),
  -- the loaded word is the halfwords 3 and 4: the jump passes over both, or leads to the first of them
  ("a word that the code jumps over", constant [0x4800, 0xe001, 0x2001, 0x4770, 0x4770] [0x4770], [], []),
  ("a word that is also run", constant [0x4800, 0xe7ff, 0x2001, 0x4770] [0x4770], [], [])]

private def memory (mayDiffer : List RV32.Reg) (parts : List Part) (assume : List Cond := []) : Challenge.AnyClaim :=
  -- `sw a1, 0(a0)`
  .rv32 { left := [0x00b52023#32, back], right := [back], assume, mayDiffer, memory := parts }

private def part (reg : RV32.Reg) (access : Access) (offset : RV32.Word := 0#32) : Part := ⟨reg, offset, 4, access⟩

/-- Claims, and whether neither side writes anything that is compared. -/
private def written : List (String × Challenge.AnyClaim × Bool) := [
  ("a register that is compared", whole [one, back] [one, back], false),
  ("only registers that may differ", whole [one, back] [two, back] [] [10#5], true),
  ("the left side alone", whole [one, back] [back], false),
  ("the right side alone", whole [back] [one, back], false),
  ("`ra`, although it may differ", whole [0x00008093#32, back] [back] [] [1#5], false),
  ("only `x0`", whole [0x00100013#32, back] [back], true),
  ("a register behind a `ret`", whole [back, one] [back], true),
  ("a register behind a jump", whole [0x0080006f#32, one, back] [back], true),
  ("a register on one way of a branch", whole [beqz, one, back] [back], false),
  ("a load into a register that is compared", whole [0x00062583#32, back] [back], false),
  ("a load into a register that may differ", whole [0x00062583#32, back] [back] [] [11#5], true),
  ("a store to memory that is compared", memory [] [part 10#5 .write], false),
  ("a store to scratch memory", memory [] [part 10#5 .scratch], true),
  ("a store where a part that is read may be", memory [] [part 10#5 .scratch, part 12#5 .read], false),
  ("a store apart from what is read",
    memory [] [part 10#5 .scratch, part 12#5 .read] [.apart (part 10#5 .scratch) (part 12#5 .read)], true),
  ("the same, said the other way round",
    memory [] [part 10#5 .scratch, part 12#5 .read] [.apart (part 12#5 .read) (part 10#5 .scratch)], true),
  ("parts side by side", memory [] [part 10#5 .scratch, part 10#5 .read 4#32], true),
  ("parts side by side, the other way", memory [] [part 10#5 .scratch 4#32, part 10#5 .read], true),
  ("parts with bytes in common", memory [] [part 10#5 .scratch, part 10#5 .read 2#32], false),
  ("an Arm register that is compared", arm [0x1840, 0x4770] [0x4770], false),
  ("an Arm register on the right", arm [0x4770] [0x1840, 0x4770], false),
  ("an Arm register that may differ", arm [0x1840, 0x4770] [0x4770] [0], true),
  ("Arm flags that are compared", arm [0x1840, 0x4770] [0x4770] [0] true, false),
  ("an Arm comparison, with the flags", arm [0x4288, 0x4770] [0x4770] [] true, false),
  ("an Arm comparison, without the flags", arm [0x4288, 0x4770] [0x4770], true),
  -- `uxtb r0, r0`
  ("an Arm instruction that sets no flags", arm [0xb2c0, 0x4770] [0x4770] [0] true, true),
  ("the same into a register that is compared", arm [0xb2c0, 0x4770] [0x4770] [] true, false),
  ("Arm code behind `bx lr`", arm [0x4770, 0x1840] [0x4770], true),
  -- `mov lr, r0`, `mov r8, r0`, `add r8, r0` and `nop`
  ("`lr`, although it may differ", arm [0x4686, 0x4770] [0x4770] [14], false),
  ("a `mov` into a register that may differ", arm [0x4680, 0x4770] [0x4770] [8], true),
  ("a `mov` into a register that is compared", arm [0x4680, 0x4770] [0x4770], false),
  ("an `add` into a register that is compared", arm [0x4480, 0x4770] [0x4770], false),
  ("`nop` alone", arm [0xbf00, 0x4770] [0x4770], true),
  ("a loaded word into a register that is compared", constant [0x4800, 0x4770, 0x0001, 0x0000] [0x4770], false),
  -- `b` over `adds r0, r0, r1`, `beq` over it, and `bx r3` before it
  ("an Arm register behind a jump", arm [0xe000, 0x1840, 0x4770] [0x4770], true),
  ("an Arm register on one way of a branch", arm [0xd000, 0x1840, 0x4770] [0x4770], false),
  ("an Arm register behind `bx r3`", arm [0x4718, 0x1840] [0x4718], true),
  ("Arm branches alone, with the flags", arm [0xd000, 0xe7ff, 0x4770] [0x4770] [] true, true)]

private def facts : IO Result := do
  sideBySide <| unreached.map fun (label, claim, left, right) => do
    let said ← Prove.little claim none
    return check s!"{label}: {said.left} and {said.right}" (said.left == left && said.right == right)

private def words : Result := .all <| [
  ([4], "instruction 4"),
  ([4, 5, 6, 7], "instructions 4 to 7"),
  ([2, 4], "instructions 2 and 4"),
  ([2, 4, 5, 6, 7, 9], "instructions 2, 4 to 7 and 9"),
  ([1, 2, 5], "instructions 1 to 2 and 5")].map fun (numbers, text) =>
    check s!"{numbers}: {Show.instructions numbers}" (Show.instructions numbers == text)

/-- The lines of a text answer behind the checkers, without those about kept proofs and certificates. -/
private def below (answer : String) : List String :=
  (((answer.splitOn "\n").dropWhile (!·.startsWith "Proof accepted by:")).drop 1).filter fun line =>
    !line.isEmpty && !line.startsWith "Used a kept proof" && !line.startsWith "Certificate: "

/-- A search goes over the inputs twice. What either time got to is reached. -/
private def twice : Result :=
  let first : Search.Trials Nat := { reached := (#[true, false, false], #[false]) }
  let second : Search.Trials Nat := { reached := (#[false, false, true], #[true]) }
  let got := (first.or second).reached
  check s!"two searches got to {got.1} and {got.2}" (got == (#[true, false, true], #[true]))

/-- The command, in each way that it answers, for claims that it proves. -/
private def answers (dir : System.FilePath) : IO Result := do
  let path (name : String) := (dir / name).toString
  let noLeft := "No trial run got to instruction 2 of the left code."
  let noRight := "No trial run got to instruction 2 of the right code."
  let nothing := "Neither side writes anything that is compared."
  let cases : List (String × Challenge.AnyClaim × String × List String × List String × String) := [
    ("shut", whole [beqz, one, back] [beqz, two, back] [zero], "equivalent", [noLeft, noRight], [],
      "\"noTrialRunReached\":{\"left\":[2],\"right\":[2]}"),
    ("free", whole [one, back] [two, back] [] [10#5], "equivalent", [nothing], [nothing],
      "\"nothingComparedIsWritten\":true"),
    ("full", whole [0x00b50533#32, back] [0x00a58533#32, back], "equivalent", [], [], ""),
    ("unlike", whole [beqz, one, back] [beqz, two, back, one], "different", [], [], "")]
  sideBySide <| cases.map fun (name, claim, word, lines, rechecked, json) => do
    let file := path s!"{name}.json"
    IO.FS.writeFile file (ClaimFile.renderAny claim)
    let kept := dir / s!"{name}-kept"
    let certificate := path s!"{name}-certificate"
    let fresh ← respond ["compare", file, "--certificate", certificate] (answers := some kept)
    let again ← respond ["compare", file] (fun _ _ _ => throw <| IO.userError "it searched") (answers := some kept)
    let asJson ← respond ["compare", file, "--json"] (answers := some kept)
    let asMarkdown ← respond ["compare", file, "--markdown"] (answers := some kept)
    let checked ← respond ["recheck", certificate]
    let checkedJson ← respond ["recheck", certificate, "--json"]
    let has (answer : String) (key : String) := answer.contains s!"\"{key}\""
    return .all [
      check s!"{name}: {fresh.1}" (fresh.1.startsWith (word ++ "\n") && below fresh.1 == lines),
      check s!"{name} from a kept proof: {again.1}" (again.1.contains "Used a kept proof" && below again.1 == lines),
      check s!"{name} as JSON: {asJson.1}" (asJson.1.contains json &&
        has asJson.1 "noTrialRunReached" == lines.any (·.startsWith "No trial") &&
        has asJson.1 "nothingComparedIsWritten" == lines.contains nothing),
      check s!"{name} as Markdown: {asMarkdown.1}"
        (lines.all (fun line => asMarkdown.1.contains s!"\n\n{line}\n") &&
          asMarkdown.1.contains "No trial run" == lines.any (·.startsWith "No trial") &&
          asMarkdown.1.contains nothing == lines.contains nothing),
      check s!"{name} checked again: {checked.1}" (checked.1.startsWith (word ++ "\n") && below checked.1 == rechecked),
      check s!"{name} checked again as JSON: {checkedJson.1}" (!has checkedJson.1 "noTrialRunReached" &&
        has checkedJson.1 "nothingComparedIsWritten" == !rechecked.isEmpty)]

def suite : Suite where
  name := "little said"
  run _ := IO.FS.withTempDir fun dir => do
    return .all [
      words,
      twice,
      .all <| written.map fun (label, claim, nothing) =>
        check s!"{label} counts as written: {!writesNothing claim}" (writesNothing claim == nothing),
      ← facts,
      ← answers dir]

end Tests.Little
