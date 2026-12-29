/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Elf
import Matchmark.Builds
import Matchmark.Certificate
import Matchmark.Prove
import Matchmark.Prove.Kept
import Matchmark.Show
import Matchmark.Trusted.Judge

/-!
# The `matchmark` command

A comparison answer starts with one word on a line of its own. Its exit code 0 means that the two
pieces of code are proved equivalent.
-/

set_option autoImplicit false

namespace Matchmark.Cli

open Lean (Json toJson)
open System (FilePath)
open Prove (Input Proposal runFor storedBy armRun)

def help : String :=
"Matchmark finds out whether two pieces of machine code do the same thing.

  matchmark claim OLD.elf NEW.elf --function NAME
      Writes a claim for the named function to standard output.

  matchmark builds OLD.elf NEW.elf [--claims DIR [--seconds N] [--rules FILE]]
                                   [--json | --markdown]
      Lists functions and compares data and other code in two programs.
      --claims DIR       write claims in this new or empty folder and compare changed functions
      --seconds N        search for a proof for about N seconds (60 if not given)
      --rules FILE       set mayDiffer, assume and memory of the claims, for all or single functions
      --json, --markdown  write the whole result as one JSON object or as Markdown, when it is complete
      Without --claims: the exit code is 0 only if every function is covered and has the same code,
      and everything else that is compared is the same. Otherwise it is 2. This is no proof.
      With --claims: 1 means a function is different; otherwise 3 means an error, 2 means a function
      or other part is not known to be the same, and 0 means all compared parts are the same.

  matchmark compare CLAIM [--certificate DIR] [--seconds N] [--fresh]
                          [--json | --markdown]
      Compares the two pieces of code in a claim file.
      --certificate DIR   keep the verdict and its proof in this new or empty folder
      --seconds N         search for a proof for about N seconds (60 if not given)
      --fresh             search even if a proof was kept, and do not keep the new one

  matchmark recheck DIR [--claim FILE] [--json | --markdown]
      Checks a certificate again, without searching.
      --claim FILE        the certificate has to be for the claim in this file

  matchmark show CLAIM
      Shows how a claim file is understood.

  matchmark --help
  matchmark --version

The first line of a compare or recheck answer is one of these words. --json prints a JSON object instead, and
--markdown prints Markdown for a pull request or the summary of a GitHub run.

  Answer       Exit code   Meaning
  equivalent   0           proved: both do the same for every input that counts
  different    1           proved: they do not, and here is an input that shows it
  unknown      2           compare found no proof, for the reason given
  rejected     2           recheck found that the certificate proves nothing
  error        3           the question could not be worked on
"

/-- What the user asked for. -/
inductive Command
  | claim (left right : FilePath) (name : String)
  | builds (old new : FilePath) (claims : Option (FilePath × Nat)) (rules : Option FilePath)
  | compare (claim : FilePath) (certificate : Option FilePath) (seconds : Nat) (fresh : Bool)
  | recheck (certificate : FilePath) (claim : Option FilePath)
  | show (claim : FilePath)
  | help
  | version

/-- Sorts arguments into plain ones and options. Every option in `known` takes a value. -/
def sort (known : List String) :
    List String → Except String (List String × List (String × String))
  | [] => .ok ([], [])
  | arg :: rest => do
    if !arg.startsWith "-" then
      let (plain, options) ← sort known rest
      return (arg :: plain, options)
    unless known.contains arg do throw s!"unknown option {arg}"
    let value :: rest := rest | throw s!"{arg} needs a value"
    let (plain, options) ← sort known rest
    if (options.lookup arg).isSome then throw s!"{arg} is given twice"
    return (plain, (arg, value) :: options)

def seconds (options : List (String × String)) : Except String Nat :=
  match options.lookup "--seconds" with
  | none => pure 60
  | some text => match ClaimFile.digits 10 text with
    | some (n + 1) => pure (n + 1)
    | _ => throw s!"--seconds needs a whole number above 0, not '{text}'"

def command : List String → Except String Command
  | ["--help"] => return .help
  | ["--version"] => return .version
  | "claim" :: rest => do
    let ([left, right], options) ← sort ["--function"] rest
      | throw "claim needs two ELF files"
    let some name := options.lookup "--function" | throw "claim needs --function NAME"
    return .claim left right name
  | "builds" :: rest => do
    let ([old, new], options) ← sort ["--claims", "--seconds", "--rules"] rest | throw "builds needs two ELF files"
    if (options.lookup "--seconds").isSome && (options.lookup "--claims").isNone then
      throw "--seconds needs --claims"
    if (options.lookup "--rules").isSome && (options.lookup "--claims").isNone then
      throw "--rules needs --claims"
    let n ← seconds options
    return .builds old new ((options.lookup "--claims").map fun path => (path, n))
      ((options.lookup "--rules").map .mk)
  | "compare" :: rest => do
    let ([claim], options) ← sort ["--certificate", "--seconds"] (rest.filter (· ≠ "--fresh"))
      | throw "compare needs one claim file"
    let seconds ← seconds options
    return .compare claim ((options.lookup "--certificate").map .mk) seconds (rest.contains "--fresh")
  | "recheck" :: rest => do
    let ([certificate], options) ← sort ["--claim"] rest
      | throw "recheck needs one certificate folder"
    return .recheck certificate ((options.lookup "--claim").map .mk)
  | "show" :: rest => do
    let ([claim], _) ← sort [] rest | throw "show needs one claim file"
    return .show claim
  | [] => throw "a command is missing"
  | other :: _ => throw s!"unknown command {other}"

/-- An answer, before it is written as text, as JSON or as Markdown. -/
structure Answer where
  word : String
  code : UInt32
  /-- lines for people -/
  text : List String
  /-- the same for programs -/
  fields : List (String × Json)
  /-- the same as blocks of Markdown -/
  markdown : List String

/-- An answer without a verdict. -/
def Answer.without (word : String) (code : UInt32) (reason : String) : Answer :=
  { word, code, text := [reason], fields := [("reason", toJson reason)], markdown := [Show.fenced reason] }

/--
What an input does, if it shows a difference within the limits on steps: the places that differ, left
and right. An input that says two things about one place shows nothing.
-/
def differences (c : Claim) (input : Input) : List (String × String × String) := Id.run do
  let regs := input.registers.map Prod.fst
  unless regs.eraseDups.length == regs.length do return []
  if input.registers.any (fun (reg, value) => reg == 0#5 && value != 0#32) then return []
  unless (Prove.sortedBytes input.bytes).length == input.bytes.length do return []
  let state := input.state
  unless c.Allows state do return []
  let parts := c.parts state.regs
  let some a := runFor c.left parts (Prove.stepLimit c.left) 0 state | return []
  let some b := runFor c.right parts (Prove.stepLimit c.right) 0 state | return []
  unless a.Aligned ∧ b.Aligned do return []
  let compared := (List.range 32).map (BitVec.ofNat 5) |>.filter (· ∉ c.mayDiffer)
  let values := ("the return address", a.target, b.target) :: compared.map fun reg =>
    (ClaimFile.regName reg, RV32.read a.regs reg, RV32.read b.regs reg)
  -- all other bytes are as they were at the start
  let stored := storedBy c.left parts (Prove.stepLimit c.left) 0 state ++
    storedBy c.right parts (Prove.stepLimit c.right) 0 state
  let bytes := (Prove.sortedBytes (stored.map fun address => (address, a.mem address))).filterMap
    fun (address, left) =>
      let right := b.mem address
      if left = right ∨ c.mayDifferAt state.regs address then none else some (address, left, right)
  return (values.filterMap fun (place, left, right) =>
      if left = right then none else some (place, s!"0x{left.toHex}", s!"0x{right.toHex}")) ++
    (Show.rows bytes).map fun (address, row) =>
      (s!"memory at 0x{address.toHex}", Show.hex (row.map Prod.fst), Show.hex (row.map Prod.snd))


def armDifferences (c : Armv6M.Claim)
    (input : List (Armv6M.Reg × Armv6M.Word) × Armv6M.Flags) : List (String × String × String) := Id.run do
  unless (input.1.map Prod.fst).eraseDups.length == input.1.length do return []
  let state : Armv6M.State := ⟨fun r => (input.1.lookup r).getD 0#32, input.2⟩
  unless c.assume.all (fun cond => decide (cond.Holds state)) do return []
  let steps := [Prove.searchStepLimit, c.left.length, c.right.length].foldl max 0
  let some a := armRun c.left c.align steps 0 state | return []
  let some b := armRun c.right c.align steps 0 state | return []
  let regs := (List.finRange 15).filter (· ∉ c.mayDiffer)
  let values := ("the return address", a.target, b.target) :: regs.map fun r =>
    (ClaimFile.armRegName r, a.state.regs r, b.state.regs r)
  let differing := values.filterMap fun (place, left, right) =>
    if left == right then none else some (place, s!"0x{left.toHex}", s!"0x{right.toHex}")
  let flags := if c.compareFlags then [Armv6M.Flag.n, .z, .c, .v] else []
  return differing ++ flags.filterMap fun f =>
    let left := f.read a.state.flags
    let right := f.read b.state.flags
    if left == right then none else some (s!"flag {ClaimFile.armFlagName f}", s!"{left}", s!"{right}")

/-- The parts of memory that hold given numbers, and how many bytes these are, if there are any. -/
def givenJson : Challenge.AnyClaim → List (String × Json)
  | .armv6m _ | .calls _ => []
  | .rv32 c => if c.known.isEmpty then [] else [("givenNumbers", Json.arr <| c.known.toArray.map fun k =>
      Json.mkObj [("part", toJson (Show.part ⟨k.reg, k.offset, k.bytes.length, .read⟩)),
        ("bytes", toJson k.bytes.length)])]

/-- The named memory of a RISC-V claim that has some, and its conditions on the input. -/
def memoryJson : Challenge.AnyClaim → List (String × Json)
  | .armv6m _ | .calls _ => []
  | .rv32 c => if c.memory.isEmpty then [] else
    [("memory", Json.arr <| c.memory.toArray.map fun p => Json.mkObj [
        ("part", toJson (Show.part p)),
        ("access", toJson (match p.access with | .read => "read" | .write => "write" | .scratch => "scratch"))]),
      ("assume", toJson (c.assume.map Show.condition))]

/-- The answer for a proof that the judge accepted. -/
def Answer.verdict (c : Certificate) (checkers : List String) : Answer :=
  let (shown, inputText, inputJson) := match c.claim with
    | .rv32 claim =>
      let values := c.input.elim [] (differences claim ·)
      let input := if values.isEmpty then none else c.input
      (values, input.map (Show.input claim), input.map Certificate.inputJson)
    | .armv6m claim =>
      let values := c.armInput.elim [] (armDifferences claim ·)
      let input := if values.isEmpty then none else c.armInput
      let describe (i : List (Armv6M.Reg × Armv6M.Word) × Armv6M.Flags) :=
        let regs := i.1.map fun (p : Armv6M.Reg × Armv6M.Word) => s!"{ClaimFile.armRegName p.1} = 0x{p.2.toHex}"
        let flags := [s!"N = {i.2.n}", s!"Z = {i.2.z}", s!"C = {i.2.c}", s!"V = {i.2.v}"]
        ", ".intercalate (regs ++ ["all other registers 0"] ++ flags)
      (values, input.map describe, input.map Certificate.armInputJson)
    | .calls _ => ([], none, none)
  { word := Certificate.verdictName c.verdict
    code := match c.verdict with | .equivalent => 0 | .different => 1
    text :=
      inputText.toList.map (fun input => s!"With {input}:") ++
      shown.map (fun (place, left, right) =>
        s!"  {place} is {left} after the left code and {right} after the right code") ++
      [(match c.claim with
        | .rv32 claim => Show.scope claim | .armv6m claim => Show.armScope claim
        | .calls claim => Show.withCalls claim),
        s!"Proof accepted by: {", ".intercalate checkers}"]
    fields :=
      givenJson c.claim ++ memoryJson c.claim ++ inputJson.toList.map ("input", ·) ++
      (if shown.isEmpty then [] else [("differences", Json.arr <| shown.toArray.map
        fun (place, left, right) => Json.mkObj [
          ("place", toJson place), ("left", toJson left), ("right", toJson right)])]) ++
      [("proofCheckers", toJson checkers)]
    markdown :=
      [Show.markdownClaim c.claim] ++
      (inputText.toList.map (Show.markdownDifference · shown)) ++
      [s!"Proof accepted by: {", ".intercalate checkers}"] }

/-- Adds what `equivalent` says little about. -/
def Answer.little (a : Answer) (l : Prove.Little) : Answer :=
  let lines := Show.little l.left l.right l.nothingWritten
  let reached := if l.left.isEmpty && l.right.isEmpty then [] else
    [("noTrialRunReached", Json.mkObj [("left", toJson l.left), ("right", toJson l.right)])]
  let written := if l.nothingWritten then [("nothingComparedIsWritten", toJson true)] else []
  { a with text := a.text ++ lines, fields := a.fields ++ reached ++ written, markdown := a.markdown ++ lines }

/-- Finds a proposal for a claim, working in an empty folder for about so many seconds. -/
abbrev Search := Challenge.AnyClaim → FilePath → Nat → IO Proposal

/-- Stops with an error if proofs cannot be judged here. -/
def needJudge : IO Unit := do
  if let some reason ← Judge.ready then throw <| IO.userError reason

/--
Has a proposed proof judged. Every verdict of `compare` comes from here, no matter if the proof was just
found or kept from an earlier run. If there is none, the result is the reason.
-/
def judged (claimAny : Challenge.AnyClaim) (proposal : Proposal) :
    IO (Except String (Certificate × List String × FilePath)) := do
  let (verdict, input, armInput, exported) ← match proposal with
    | .none reason => return .error reason
    | .equivalent exported _ => pure (Verdict.equivalent, none, none, exported)
    | .different input exported => pure (Verdict.different, some input, none, exported)
    | .armDifferent input exported => pure (Verdict.different, none, some input, exported)
    | .callsDifferent _ exported => pure (Verdict.different, none, none, exported)
  match ← Judge.judgeFor claimAny verdict exported with
  | .rejected reason =>
    return .error s!"The search came up with a proof, but {reason}"
  | .notJudged reason =>
    return .error s!"The search came up with a proof that was not judged: {reason}"
  | .accepted checkers =>
    let c : Certificate := { claim := claimAny, verdict, input, armInput, madeBy := Certificate.thisProgram }
    let noDifference := match claimAny with
      | .rv32 claim => input.elim true (differences claim · |>.isEmpty)
      | .armv6m claim => armInput.elim true (armDifferences claim · |>.isEmpty)
      | .calls _ => false
    if verdict == .different && noDifference then
      return .error s!"The proposed input does not show a difference within {Prove.searchStepLimit} steps."
    return .ok (c, checkers, exported)

/-- `answers` is the folder with the proofs of earlier runs, if one is to be used. -/
def compare (path : FilePath) (certificate : Option FilePath) (seconds : Nat) (answers : Option FilePath)
    (search : Search) : IO Answer := do
  let asked ← ClaimFile.load path
  certificate.forM Certificate.checkFree
  let about (claim reason : String) : Answer :=
    let answer := Answer.without "unknown" 2 reason
    { answer with markdown := answer.markdown ++ [claim] }
  -- there are no proofs about moved variables, so such a claim gets neither a search nor a kept proof
  let ⟨claimAny, refused⟩ ← match asked with
    | .plain loaded => pure loaded
    | .calls claim refused => pure { claim := .calls claim, refused }
    | .variables claim refused =>
      let names := ", ".intercalate (claim.variables.map (Show.printable ·.name))
      let reason := if claim.variables.isEmpty
        then "The claim has addresses in registers or a value of gp for each side, and Matchmark has no proofs about them."
        else s!"The claim has variables that moved: {names}. Matchmark has no proofs about them."
      return about (Show.fenced (Show.withVariables claim)) (reason ++ refused.elim "" ("\n" ++ ·))
  let unknown (reason : String) :=
    let answer := about (Show.markdownClaim claimAny) reason
    -- an answer with a verdict says what the claim is about; one without does so if the claim names memory
    let scope := match claimAny with
      | .rv32 claim => if claim.memory.isEmpty then [] else [Show.scope claim]
      | .armv6m _ | .calls _ => []
    { answer with
      text := answer.text ++ scope
      fields := answer.fields ++ givenJson claimAny ++ memoryJson claimAny }
  if let some reason := refused then return unknown reason
  needJudge
  IO.FS.withTempDir fun keptDir => IO.FS.withTempDir fun dir => do
    -- whatever is wrong with a kept proof, even an error, only means that the search starts
    let kept ← (do
      let some answers := answers | return .error ""
      judged claimAny (← Prove.Kept.find answers claimAny keptDir)).toBaseIO
    let (c, checkers, exported, isKept, shown, reached) ← match kept with
      | .ok (.ok (c, checkers, exported)) => pure (c, checkers, exported, true, [], none)
      | _ =>
        answers.forM (Prove.Kept.forget · claimAny)
        let proposal ← search claimAny dir seconds
        match ← judged claimAny proposal with
        | .error reason => return unknown reason
        | .ok (c, checkers, exported) =>
          answers.forM (Prove.Kept.keep · c checkers exported)
          -- what the search says that the inputs and answers of a proof about calls show; the proof says the rest
          let shown := match proposal with | .callsDifferent shown _ => shown.map Show.printable | _ => []
          pure (c, checkers, exported, false, shown, proposal.reached)
    let answer := Answer.verdict c checkers
    let answer ← if c.verdict != .equivalent then pure answer else
      pure (answer.little (← Prove.little claimAny reached))
    let answer := { answer with
      text := shown ++ answer.text
      fields := (if shown.isEmpty then [] else [("example", toJson shown)]) ++ answer.fields
      markdown := (if shown.isEmpty then [] else [Show.fenced ("\n".intercalate shown)]) ++ answer.markdown }
    let answer := if !isKept then answer else { answer with
      text := answer.text ++ ["Used a kept proof, which was checked again now. --fresh searches anew."]
      fields := answer.fields ++ [("keptProof", toJson true)]
      markdown := answer.markdown ++ ["Used a kept proof, which was checked again now. `--fresh` searches anew."] }
    let some dir := certificate | return answer
    Certificate.write dir c checkers exported
    return { answer with
      text := answer.text ++ [s!"Certificate: {dir}"]
      fields := answer.fields ++ [("certificate", toJson dir.toString)]
      markdown := answer.markdown ++ ["Certificate:", Show.fenced dir.toString] }

def recheck (dir : FilePath) (wanted : Option FilePath) : IO Answer := do
  unless ← dir.isDir do throw <| IO.userError s!"there is no folder {dir}"
  let wanted ← wanted.mapM fun path => return (path, ← ClaimFile.loadAny path)
  needJudge
  let rejected := Answer.without "rejected" 2
  match ← (Certificate.read dir).toBaseIO with
  | .error e => return rejected e.toString
  | .ok c =>
    if let some (path, ⟨claim, refused⟩) := wanted then
      if let some reason := refused then return rejected s!"{path}: {reason}"
      if ClaimFile.renderAny claim != ClaimFile.renderAny c.claim then return rejected s!"The certificate is not for the claim in {path}."
    match ← Judge.judgeFor c.claim c.verdict (Certificate.proof dir) with
    | .notJudged reason => throw <| IO.userError reason
    | .rejected reason =>
      let maker := if c.madeBy = Certificate.thisProgram then "" else
        s!"\nIt was made by {c.madeBy}, and this is {Certificate.thisProgram}."
      return rejected s!"The proof is no good: {reason}{maker}"
    | .accepted checkers =>
      let (noDifference, limit) := match c.claim with
        | .rv32 claim =>
          (c.input.elim true (differences claim · |>.isEmpty), s!" within {Prove.searchStepLimit} steps")
        | .armv6m claim =>
          (c.armInput.elim true (armDifferences claim · |>.isEmpty), s!" within {Prove.searchStepLimit} steps")
        -- a proof of `different` about calls names no input, and the theorem says the rest
        | .calls _ => (false, "")
      if c.verdict == .different && noDifference then
        return rejected s!"The certificate's input does not show a difference{limit}."
      let answer := Answer.verdict c checkers
      -- no trial runs here, so only the line about what is written
      let answer := answer.little { nothingWritten := c.verdict == .equivalent && Prove.writesNothing c.claim }
      let code := match c.claim with
        | .rv32 claim => some (Show.code claim) | .armv6m claim => some (Show.armCode claim) | .calls _ => none
      return { answer with text := code.toList ++ answer.text }

def printed (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-- What the command prints, and its exit code. Without the folder `answers` no proofs are kept. -/
def respond (args : List String) (search : Search := Prove.propose) (answers : Option FilePath := none)
    (say : String → IO Unit := printed) : IO (String × UInt32) := do
  let json := args.contains "--json"
  let markdown := args.contains "--markdown"
  let write (a : Answer) : String × UInt32 :=
    (if json && !markdown then (Json.mkObj (("answer", toJson a.word) :: a.fields)).compress ++ "\n"
      else if markdown && !json then
        "\n\n".intercalate (s!"## Matchmark: {a.word}" :: a.markdown) ++ "\n"
      else "\n".intercalate (a.word :: a.text) ++ "\n", a.code)
  try
    if json && markdown then
      return write (.without "error" 3 "--json and --markdown cannot be used together")
    match command (args.filter fun arg => arg ≠ "--json" ∧ arg ≠ "--markdown") with
    | .error reason => return write (.without "error" 3 s!"{reason}; see matchmark --help")
    | .ok .help => return (help, 0)
    | .ok .version => return (Certificate.thisProgram ++ "\n", 0)
    | .ok (.claim left right name) =>
      if json then return write (.without "error" 3 "claim does not accept --json")
      if markdown then return write (.without "error" 3 "claim does not accept --markdown")
      return (← Elf.claim left right name, 0)
    | .ok (.builds old new claims rules) =>
      let report ← match claims with
      | none => Builds.list old new
      | some (dir, seconds) =>
        needJudge
        Builds.answer old new dir (fun path => do
          try
            let result ← compare path none seconds answers search
            return (result.word, result.text)
          catch e => return ("error", [e.toString])) (if json || markdown then fun _ => pure () else say)
          rules
      return (report.output json markdown claims.isSome, report.code)
    | .ok (.show path) =>
      if markdown then return write (.without "error" 3 "show does not accept --markdown")
      return (Show.asked (← ClaimFile.load path), 0)
    | .ok (.compare path certificate seconds fresh) =>
      return write (← compare path certificate seconds (if fresh then none else answers) search)
    | .ok (.recheck dir claim) => return write (← recheck dir claim)
  catch e => return write (.without "error" 3 e.toString)

/--
Prints what the command line asks for and returns the exit code. The output of `claim` is meant for a
file, so its errors go to standard error, where they are seen.
-/
def run (args : List String) : IO UInt32 := do
  let (text, code) ← respond args (answers := ← Prove.Kept.folder)
  let isClaim := (args.filter fun arg => arg ≠ "--json" ∧ arg ≠ "--markdown").head? == some "claim"
  if isClaim && code != 0 then IO.eprint text else IO.print text
  return code

end Matchmark.Cli
