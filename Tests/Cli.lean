/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Cli
import Tests.Different
import Tests.Samples
import Tests.Judge

/-! Checks the command: what it prints, its exit codes, and certificates. -/

namespace Tests.Cli

open Lean (Json toJson)
open Matchmark Matchmark.Prove Matchmark.Cli Samples
open System (FilePath)

/-- Whether the command answers with this word and exit code and mentions this. -/
def expect (label : String) (answer : String × UInt32) (word : String) (code : UInt32)
    (mentions : String := "") : Result :=
  check s!"{label}: exit code {answer.2}\n{answer.1}" <|
    answer.2 == code && answer.1.startsWith (word ++ "\n") && answer.1.contains mentions

def wrongArguments : List (List String × String) := [
  ([], "a command is missing; see matchmark --help"),
  (["campare", "a.json"], "unknown command campare"),
  (["--help", "compare"], "unknown command --help"),
  (["compare"], "compare needs one claim file"),
  (["compare", "a.json", "b.json"], "compare needs one claim file"),
  (["compare", "a.json", "--certificate"], "--certificate needs a value"),
  (["compare", "a.json", "--claim", "b.json"], "unknown option --claim"),
  (["compare", "a.json", "--seconds", "0"], "--seconds needs a whole number above 0, not '0'"),
  (["compare", "a.json", "--seconds", "1.5"], "--seconds needs a whole number above 0"),
  (["compare", "a.json", "--seconds", "1", "--seconds", "2"], "--seconds is given twice"),
  (["recheck"], "recheck needs one certificate folder"),
  (["recheck", "a", "--seconds", "1"], "unknown option --seconds"),
  (["show", "a.json", "b.json"], "show needs one claim file")]

/-- Copies a certificate and changes one of its files. No new content means that it is deleted. -/
def tamper (certificate copy : FilePath) (name : String) (change : String → Option String) :
    IO Unit := do
  IO.FS.createDirAll copy
  for file in ["claim.json", "certificate.json", "proof.export"] do
    let text ← IO.FS.readFile (certificate / file)
    if let some text := if file = name then change text else some text then
      IO.FS.writeFile (copy / file) text

/-- Other text in place of some text. -/
def swap (old new text : String) : Option String := some (text.replace old new)

/--
Changes that make a certificate worthless: the file, a name for the change, the change, and what
the answer mentions.
-/
def changes : List (String × String × (String → Option String) × String) := [
  ("claim.json", "code", swap "00a58533" "00a50533", "The proof is no good: it does not prove"),
  ("claim.json", "layout", swap "[]" "[ ]", "is not written the way Matchmark writes it"),
  ("claim.json", "nothing", fun _ => none, "claim.json"),
  ("certificate.json", "verdict", swap "\"equivalent\"" "\"different\"",
    "The proof is no good: it does not prove this claim"),
  ("certificate.json", "word", swap "\"equivalent\"" "\"proved\"", "unknown verdict 'proved'"),
  ("certificate.json", "format", swap "\"format\": 1" "\"format\": 2", "only format 1 is supported"),
  ("certificate.json", "nothing", fun _ => none, "certificate.json"),
  ("proof.export", "half", fun text => some (text.take (text.length / 2)).toString,
    "The proof is no good"),
  ("proof.export", "nothing", fun _ => none, "proof.export")]

/-- What an input shows about `movs r0, #0` against `movs r0, #1`. -/
def armShown : Result :=
  let c := Tests.Judge.armDifference
  let r0 := ("r0", "0x00000000", "0x00000001")
  let z := ("flag Z", "true", "false")
  .all <| [
    ("a register", c, [(14, 1#32)], [r0]),
    ("a flag, if flags count", { c with compareFlags := true }, [(14, 1#32)], [r0, z]),
    ("no register that may differ", { c with mayDiffer := [0], compareFlags := true }, [(14, 1#32)], [z]),
    ("nothing if the code does not return", c, [(14, 2#32)], []),
    ("nothing if a condition does not hold", { c with assume := [.flag .n true] }, [(14, 1#32)], []),
    ("nothing if a register is given twice", c, [(14, 1#32), (14, 1#32)], [])].map
      fun (label, c, regs, shown) => check s!"an Arm input shows {label}" <|
        armDifferences c (regs, ⟨false, false, false, false⟩) == shown

/-- Two places that differ, a register and a flag, are both in the answer as Markdown. -/
def markdownPlaces : Result :=
  let c := { Tests.Judge.armDifference with compareFlags := true }
  let answer := Answer.verdict
    ⟨.armv6m c, .different, none, some ([(14, 1#32)], ⟨false, false, false, false⟩), ""⟩ []
  let text := "\n\n".intercalate answer.markdown
  check s!"two places as Markdown:\n{text}" <|
    text.contains "| r0 | `0x00000000` | `0x00000001` |\n| flag Z | `true` | `false` |"

/-- Whether a command line prints text that starts like this, and nothing on the other output. -/
def prints (args : List String) (code : UInt32) (output error : String) : IO Result := do
  let [printed, reported] ← (List.range 2).mapM fun _ => IO.mkRef { : IO.FS.Stream.Buffer } | return .all []
  let ended ← IO.withStdout (.ofBuffer printed) <| IO.withStderr (.ofBuffer reported) <| run args
  let [printed, reported] ← [printed, reported].mapM fun buffer =>
    return String.fromUTF8! (← buffer.get).data | return .all []
  let fits (text start : String) := text.startsWith start && text.isEmpty == start.isEmpty
  return check s!"{args}: exit code {ended}\n{printed}--- standard error ---\n{reported}" <|
    ended == code && fits printed output && fits reported error

/-- Exercise the Arm search, certificate, and changes to its input and claim. -/
def armSearch (dir : FilePath) : IO Result := do
  let path := dir / "arm-search.json"
  let certificate := dir / "arm-search-certificate"
  let c := Tests.Judge.armDifference
  IO.FS.writeFile path (ClaimFile.renderAny (.armv6m c))
  let answer ← respond ["compare", path.toString, "--seconds", "2", "--certificate", certificate.toString]
  let rechecked ← respond ["recheck", certificate.toString]
  let changedInput := dir / "arm-search-input-changed"
  tamper certificate changedInput "certificate.json" (swap "0x00000001" "0x00000000")
  let badInput ← respond ["recheck", changedInput.toString]
  let changedClaim := dir / "arm-search-claim-changed"
  tamper certificate changedClaim "claim.json" (swap "2001" "2002")
  let badClaim ← respond ["recheck", changedClaim.toString]
  -- `adds r0, r0, r1` and `adds r0, r1, r0`, with the flags
  let swapped : Armv6M.Claim := ⟨[0x1840, 0x4770], [0x1808, 0x4770], [.bit 14 0 true], [], true⟩
  let same := dir / "arm-search-same.json"
  let sameCertificate := dir / "arm-search-same-certificate"
  IO.FS.writeFile same (ClaimFile.renderAny (.armv6m swapped))
  let equivalent ← respond ["compare", same.toString, "--certificate", sameCertificate.toString]
  let equivalentAgain ← respond ["recheck", sameCertificate.toString]
  -- `subs r0, r1, r0` in place of the sum
  let changedSame := dir / "arm-search-same-changed"
  tamper sameCertificate changedSame "claim.json" (swap "1808" "1a08")
  let badSame ← respond ["recheck", changedSame.toString]
  let changedFlags := dir / "arm-search-flags-changed"
  tamper sameCertificate changedFlags "claim.json" (swap "\"compareFlags\": true" "\"compareFlags\": false")
  let badFlags ← respond ["recheck", changedFlags.toString]
  let changedVerdict := dir / "arm-search-verdict-changed"
  tamper sameCertificate changedVerdict "certificate.json" (swap "\"equivalent\"" "\"different\"")
  let badVerdict ← respond ["recheck", changedVerdict.toString]
  -- without the condition on `lr` nothing has to return
  let even := dir / "arm-search-even.json"
  IO.FS.writeFile even (ClaimFile.renderAny (.armv6m { swapped with assume := [] }))
  let unknown ← respond ["compare", even.toString, "--seconds", "5"]
  -- proofs that are good, but not for what the search says about them
  let proof := certificate / "proof.export"
  let flags : Armv6M.Flags := ⟨false, false, false, false⟩
  IO.FS.writeFile (dir / "arm-search-other.json") (ClaimFile.render (claim [0x00150513#32] [0x00250513#32]))
  let wrong ← ([
    ("an Arm input that shows nothing", "arm-search.json", .armDifferent ([(14, 2#32)], flags) proof,
      "The proposed input does not show a difference"),
    ("a RISC-V input for Arm code", "arm-search.json", .different { registers := [(1#5, 1#32)] } proof,
      "The proposed input does not show a difference"),
    ("the proof of a difference for the same Arm code", "arm-search.json", .equivalent proof,
      "The search came up with a proof, but it does not prove this claim"),
    ("an Arm input and proof for RISC-V code", "arm-search-other.json",
      .armDifferent ([(14, 1#32)], flags) proof,
      "The search came up with a proof, but it does not prove this claim")] :
      List (String × String × Proposal × String)).mapM fun (name, file, proposal, message) =>
    return expect name (← respond ["compare", (dir / file).toString] fun _ _ _ => return proposal)
      "unknown" 2 message
  return .all <| wrong ++ [expect "Arm search" answer "different" 1 "Proof accepted",
    expect "Arm recheck" rechecked "different" 1 "Proof accepted",
    expect "changed Arm input" badInput "rejected" 2,
    expect "changed Arm claim" badClaim "rejected" 2,
    expect "a swapped Arm sum" equivalent "equivalent" 0 "Proof accepted",
    expect "a swapped Arm sum again" equivalentAgain "equivalent" 0 "Proof accepted",
    expect "a changed claim about a swapped Arm sum" badSame "rejected" 2,
    expect "changed flags in a searched Arm certificate" badFlags "rejected" 2,
    expect "changed verdict in a searched Arm certificate" badVerdict "rejected" 2,
    expect "no condition on `lr`" unknown "unknown" 2 "lowest bit of `lr`"]

/-- Text that would be a title, a link, a table and HTML if it got out of its block of code. -/
def breakout : String := "```\n# title\n<b>x</b> [y](https://example.com) | z |"

/-- Whether an answer in Markdown shows `breakout` only inside a fence that it cannot close. -/
def held (label : String) (answer : String × UInt32) (word : String) (code : UInt32) : Result :=
  check s!"{label}: exit code {answer.2}\n{answer.1}" <|
    answer.2 == code && answer.1.startsWith s!"## Matchmark: {word}\n\n````\n" &&
    answer.1.contains breakout && (answer.1.splitOn "````").length == 3

/-- Answers in Markdown. Uses the certificates that `certificates` makes, so it makes its own. -/
def markdown (dir same differs : FilePath) : IO Result := do
  let path (name : String) := (dir / name).toString
  let compare (claim : String) (proposal : Proposal) (more : List String := []) : IO (String × UInt32) :=
    respond (["compare", path claim, "--markdown"] ++ more) fun _ _ _ => return proposal
  let answers (label : String) (answer : String × UInt32) (word : String) (code : UInt32)
      (mentions : List String) : Result :=
    check s!"{label}: exit code {answer.2}\n{answer.1}" <|
      answer.2 == code && answer.1.startsWith s!"## Matchmark: {word}\n\n" &&
      mentions.all (answer.1.contains ·)
  let equal ← compare "swapped.json" (.equivalent same) ["--certificate", path "md```cert"]
  let different ← compare "orAdd.json" (.different orAddInput differs) ["--certificate", path "md-diff"]
  let unknown ← compare "swapped.json" (.none breakout)
  let rechecked ← respond ["recheck", path "md-diff", "--markdown"]
  -- text from a claim file and from a certificate, which other people may have written
  let json := (toJson breakout).compress
  IO.FS.writeFile (dir / "hostile.json") <|
    (ClaimFile.render swapped).replace "\"mayDiffer\": []" s!"\"mayDiffer\": [{json}]"
  let badClaim ← respond ["compare", path "hostile.json", "--markdown"]
  tamper (dir / "md-diff") (dir / "md-hostile") "certificate.json" fun text =>
    some ((text.replace "\"matchmark " s!"\"{(json.drop 1).dropEnd 1}").replace "\"different\"" "\"equivalent\"")
  let badCertificate ← respond ["recheck", path "md-hostile", "--markdown"]
  let both ← respond ["compare", path "swapped.json", "--markdown", "--json"]
    fun _ _ _ => throw <| IO.userError "it searched first"
  let shown ← respond ["show", path "swapped.json", "--markdown"]
  return .all [
    markdownPlaces,
    answers "show has no Markdown" shown "error" 3 ["show does not accept --markdown"],
    answers "equivalent as Markdown" equal "equivalent" 0 ["- Inputs: every input\n", "| Left | Right |",
      "`00b50533  add a0, a0, a1`", "Proof accepted by: Lean default, ",
      s!"Certificate:\n\n````\n{path "md```cert"}\n````\n"],
    answers "different as Markdown" different "different" 1 ["| Left | Right |",
      "With a0 = 0x00000001, a1 = 0x00000003, all other registers 0:",
      "| a0 | `0x00000003` | `0x00000004` |"],
    answers "unknown as Markdown" unknown "unknown" 2 ["````\n" ++ breakout ++ "\n````\n\n- Inputs:"],
    answers "recheck as Markdown" rechecked "different" 1 ["| Left | Right |",
      "| a0 | `0x00000003` | `0x00000004` |", "Proof accepted by: "],
    held "text from a claim file" badClaim "error" 3,
    held "text from a certificate" badCertificate "rejected" 2,
    expect "Markdown and JSON together" both "error" 3 "--json and --markdown cannot be used together"]

/-- What the command prints where. `claim` keeps errors out of the file that its output goes to. -/
def outputs (dir : FilePath) : IO Result := do
  let claim (name : String) := ["claim", "Tests/data/elf-left.o", "Tests/data/elf-right.o", "--function", name]
  return .all <| ← [
    prints (claim "example") 0 "{\"right\":" "",
    prints (claim "missing") 3 "" "error\n",
    prints ["claim"] 3 "" "error\nclaim needs two ELF files",
    prints ("--json" :: claim "example") 3 "" "{\"answer\":\"error\"",
    prints ("--markdown" :: claim "example") 3 "" "## Matchmark: error\n",
    prints ["show", (dir / "claim").toString] 3 "error\n" "",
    prints ["show", (dir / "swapped.json").toString] 0 "Left:\n" "",
    prints ["compare", "claim", "--seconds", "0"] 3 "error\n--seconds" ""].mapM id

def certificates (dir same differs : FilePath) : IO Result := do
  let path (name : String) := (dir / name).toString
  let compare (claim folder : String) (proposal : Proposal) : IO (String × UInt32) :=
    respond ["compare", path claim, "--certificate", path folder] fun _ _ _ => return proposal
  let made ← compare "swapped.json" "one" (.equivalent same)
  let madeToo ← compare "orAdd.json" "two" (.different orAddInput differs)
  let tampered := changes.map fun (file, label, change, message) => do
    let copy := dir / s!"{file}-{label}"
    tamper (dir / "one") copy file change
    return expect s!"{file}, {label}" (← respond ["recheck", copy.toString]) "rejected" 2 message
  let recheck (label : String) (args : List String) (word : String) (code : UInt32)
      (mentions : String) : IO Result := do
    return expect label (← respond ("recheck" :: args)) word code mentions
  let otherVersion := do
    let copy := dir / "other-version"
    tamper (dir / "one") copy "certificate.json" (swap "matchmark 0" "matchmark 99.0")
    tamper copy (dir / "other-version-and-proof") "proof.export" fun _ => some ""
    return expect "another version is named" (← respond ["recheck", path "other-version-and-proof"])
      "rejected" 2 "It was made by matchmark 99.0"
  let alias := do
    let copy := dir / "alias-input"
    tamper (dir / "two") copy "certificate.json" fun text =>
      some (text.replace "\"a0\":" "\"x10\": \"0x00000000\", \"a0\":")
    return expect "two names for one input register" (← respond ["recheck", copy.toString])
      "rejected" 2 "The certificate's input does not show a difference within 4096 steps."
  return .all [
    expect "a certificate for the same" made "equivalent" 0 "Certificate: ",
    expect "a certificate for a difference" madeToo "different" 1 "Certificate: ",
    ← sideBySide <| [
      recheck "a good certificate" [path "one"] "equivalent" 0 "00a58533  add a0, a1, a0",
      recheck "a certificate for this claim" [path "one", "--claim", path "swapped.json"]
        "equivalent" 0 "",
      recheck "a certificate for another claim" [path "one", "--claim", path "orAdd.json"]
        "rejected" 2 "The certificate is not for the claim in ",
      recheck "a certificate for a difference" [path "two"] "different" 1
        "a0 is 0x00000003 after the left code and 0x00000004 after the right code",
      recheck "no certificate" [path "nowhere"] "error" 3 "there is no folder ",
      otherVersion, alias] ++ tampered]

/--
Claims with calls. The code is that of `swapped.json`, so a command that left out the calls would call it
`equivalent`.
-/
def withCalls (dir same : FilePath) : IO Result := do
  let path (name : String) := (dir / name).toString
  let function := "\"function\": {\"name\": \"f\", \"left\": \"0x1000\", \"right\": \"0x1000\", " ++
    "\"arguments\": [\"a0\", \"a1\"], \"results\": [\"a0\"]}"
  let piece (word : String) := s!"[\{\"at\": \"0x1000\", \"code\": [\"{word}\", \"00008067\"]}]"
  let calls := s!"\{\"format\": 3, \"processor\": \"rv32i\", {function}, \"left\": {piece "00b50533"}, " ++
    s!"\"right\": {piece "00a58533"}, \"calls\": []}"
  IO.FS.writeFile (dir / "calls.json") calls
  IO.FS.writeFile (dir / "calls-mul.json") (calls.replace "00a58533" "02b50533")
  let searched : Search := fun _ _ _ => throw <| IO.userError "it searched"
  let reason := "The claim has calls, and Matchmark has no proofs about calls."
  -- a kept proof of the same code, without calls
  let kept := dir / "calls-kept"
  let plain ← respond ["compare", path "swapped.json", "--certificate", path "calls-certificate"]
    (fun _ _ _ => return .equivalent same) (answers := some kept)
  let answers := do return (← kept.readDir).size
  let before ← answers
  let compared ← respond ["compare", path "calls.json"] searched (answers := some kept)
  let after ← answers
  let json ← respond ["compare", path "calls.json", "--json"] searched
  let markdown ← respond ["compare", path "calls.json", "--markdown"] searched
  let certified ← respond ["compare", path "calls.json", "--certificate", path "calls-none"] searched
  let written ← (dir / "calls-none").pathExists
  let multiplies ← respond ["compare", path "calls-mul.json"] searched
  let shown ← respond ["show", path "calls.json"]
  let rechecked ← respond ["recheck", path "calls-certificate", "--claim", path "calls.json"]
  let copy := dir / "calls-in-certificate"
  tamper (dir / "calls-certificate") copy "claim.json" fun _ => some calls
  let inCertificate ← respond ["recheck", copy.toString]
  let built ← respond ["builds", path "calls.json", path "calls.json"]
  let claimed ← respond ["claim", path "calls.json", path "calls.json", "--function", "f"]
  return .all [
    expect "a proof of the same code without calls" plain "equivalent" 0 "Certificate: ",
    check s!"it was kept: {before}" (before > 0),
    expect "compare a claim with calls" compared "unknown" 2 reason,
    check "no kept proof is used or made for it" (after == before && !(compared.1.contains "kept")),
    check s!"as JSON: {json.1}" (json.2 == 2 && json.1.startsWith "{\"answer\":\"unknown\"" && json.1.contains reason),
    check s!"as Markdown: {markdown.1}" (markdown.2 == 2 && markdown.1.startsWith "## Matchmark: unknown\n\n" &&
      markdown.1.contains reason && markdown.1.contains "Compared function: f"),
    expect "no certificate is made" certified "unknown" 2 reason,
    check "no certificate folder is made" (!written),
    expect "a multiplication is named as well" multiplies "unknown" 2
      (reason ++ "\nrv32i processors do not have instruction 1 of the right code at 0x00001000, 02b50533"),
    check s!"show: {shown.1}" (shown.2 == 0 && shown.1.startsWith "Compared function: f: "),
    expect "a certificate is not for a claim with calls" rechecked "error" 3 "calls.json: the claim has calls",
    expect "a certificate cannot hold a claim with calls" inCertificate "rejected" 2 "claim.json: the claim has calls",
    check s!"builds does not take it: {built.1}" (built.2 == 3 && built.1.startsWith "error\n"),
    check s!"claim does not take it: {claimed.1}" (claimed.2 == 3 && claimed.1.startsWith "error\n")]

/-- Checks build-comparison command outputs and exit codes. -/
def buildCommands : IO Result := do
  let table := "Tests/data/elf-table.elf"
  let old := "Tests/data/elf-builds-old.elf"
  let new := "Tests/data/elf-builds-new.elf"
  let cases : List (List String × UInt32 × String) := [
    (["builds", table, table], 0, "same code"),
    (["builds", old, new], 2, "changed"),
    (["builds", "missing-file", new], 3, "error\n"),
    (["builds", old], 3, "error\n"),
    (["builds", old, new], 2, "only in old                 only_old\n"),
    (["builds", old, new, "--seconds", "1"], 3, "--seconds needs --claims"),
    (["builds", old, new, "--claims"], 3, "--claims needs a value"),
    (["builds", old, new, "--claims", "a", "--claims", "b"], 3, "--claims is given twice"),
    (["builds", old, new, "--json"], 3, "builds does not accept --json or --markdown"),
    (["builds", old, new, "--markdown"], 3, "builds does not accept --json or --markdown")]
  let checks ← cases.mapM fun (args, want, expected) => do
    let (text, code) ← respond args
    return check s!"builds {args}" (code == want && text.contains expected && !(text.contains "equivalent"))
  return .all checks

/-- Saves real build claims and checks fresh certificates for both verdicts. -/
def buildProofs (dir : FilePath) : IO Result := do
  let claims := dir / "build-claims"
  let lines ← IO.mkRef ([] : List String)
  let (text, code) ← respond ["builds", "Tests/data/elf-claims-old.elf", "Tests/data/elf-claims-new.elf",
    "--claims", claims.toString] (say := fun line => lines.modify (· ++ [line]))
  let output := "\n".intercalate (← lines.get)
  let checkClaim (name word : String) (want : UInt32) := do
    let path := claims / s!"{name}.json"
    let cert := dir / s!"build-cert-{name}"
    let made ← respond ["compare", path.toString, "--certificate", cert.toString]
    let checked ← respond ["recheck", cert.toString, "--claim", path.toString]
    return .all [expect s!"build claim {name}" made word want "Certificate:",
      expect s!"recheck build claim {name}" checked word want "Proof accepted"]
  let seenSeconds ← IO.mkRef ([] : List Nat)
  let (secondsText, secondsCode) ← respond
    ["builds", "Tests/data/elf-claims-old.elf", "Tests/data/elf-claims-new.elf",
      "--claims", (dir / "build-seconds").toString, "--seconds", "7"]
    (search := fun _ _ seconds => do
      seenSeconds.modify (· ++ [seconds])
      return .none "test search") (say := fun _ => pure ())
  let seen ← seenSeconds.get
  let executable ← IO.FS.realPath ".lake/build/bin/matchmark"
  let unready ← IO.Process.output {
    cmd := executable.toString
    args := #["builds", "Tests/data/elf-table.elf", "Tests/data/elf-table.elf",
      "--claims", (dir / "unready").toString]
    env := #[("PATH", some dir.toString)] }
  return .all [
    check "builds requires the judge even for unchanged code" (unready.exitCode == 3 &&
      unready.stdout.startsWith "error\n" && !(← (dir / "unready").pathExists)),
    check "builds passes seconds to the search" (secondsText == "" && secondsCode == 2 && seen == [7, 7, 7]),
    check "builds streams real verdicts" (text == "" && code == 1 &&
      output.contains "changed, equivalent         clear" &&
      output.contains "changed, different          sum"),
    ← checkClaim "clear" "equivalent" 0,
    ← checkClaim "sum" "different" 1]

def suite : Suite where
  name := "command"
  run _ := IO.FS.withTempDir fun dir => do
    let loop := claim [0x00300293#32, 0xfff28293#32, 0xfe029ee3#32,
      0x00150513#32] [] [] [5]
    -- `beqz a0, 8; j .`
    let endless := claim [0x00050463#32, 0x0000006f#32] []
    -- `beqz a0, 8; ecall`
    let stuck := claim [] [0x00050463#32, 0x00000073#32]
    -- `beqz a0, 8; mul a0, a0, a1`
    let times := [0x00050463#32, 0x02b50533#32]
    let memA : Part := ⟨10#5, 0#32, 4, .write⟩
    let memB : Part := ⟨11#5, 0#32, 4, .write⟩
    let claims := [("loop.json", loop), ("endless.json", endless), ("stuck.json", stuck),
      ("sometimes.json", claim times times), ("swapped.json", swapped),
      ("orAdd.json", orAdd), ("withinLimit.json", withinLimit),
      ("named.json", withMemory swapped), ("named-differs.json", withMemory orAdd),
      -- `beqz a0, 8; lw a0, 0(a0)`
      ("loads.json", withMemory (claim [0x00050463#32, 0x00052503#32] [0x00050463#32, 0x00052503#32])),
      -- `c.add a0, a1; c.jr ra` against `add a0, a1, a0; ret`
      ("compressed.json", { swapped with left := [0x952e#16, 0x8082#16] }),
      -- `c.j` into the middle of a 32-bit instruction whose upper half is `c.jr ra`, against `c.jr ra`
      ("middle.json", ⟨[0xa011#16, 0x80828513#32], [0x8082#16], [], [], []⟩),
      ("misaligned.json", misaligned), ("product.json", product), ("quotients.json", quotients),
      -- `sub a0, a0, a1; snez a0, a0` against `li a0, 1`
      ("apart.json",
        { claim [0x40b50533#32, 0x00a03533#32] [0x00100513#32] [.apart memA memB] with memory := [memA, memB] }),
      -- `sw s0, -4(sp)` against nothing
      ("stack.json", { claim [0xfe812e23#32] [] [.multipleOf 2#5 4] with
        memory := [memA, ⟨2#5, 0xfffffff0#32, 16, .scratch⟩] }),
      -- `lw a2, 0(a1); sw a2, 0(a0)` against `lw a2, 0(a1)`
      ("copy.json", { claim [0x0005a603#32, 0x00c52023#32] [0x0005a603#32] [.multipleOf 10#5 4, .multipleOf 11#5 4] with
        memory := [memA, memB] }),
      -- `sw s0, -8(sp)` against nothing
      ("frame.json", { claim [0xfe812c23#32] [] [.multipleOf 2#5 16, .multipleOf 10#5 16] with
        memory := [memA, ⟨2#5, 0xfffffff0#32, 16, .scratch⟩] })]
    for (name, c) in claims do IO.FS.writeFile (dir / name) (ClaimFile.render c)
    let memoryClaim := { swapped with memory := [memA, memB], assume := [.multipleOf 10#5 4, .apart memA memB] }
    let memoryPath := dir / "memory.json"
    IO.FS.writeFile memoryPath (ClaimFile.render memoryClaim)
    let memoryShown ← respond ["show", memoryPath.toString]
    -- the same claims for a processor that cannot multiply
    for (name, c) in [("unsupported.json", product), ("unsupported-quotients.json", quotients)] do
      IO.FS.writeFile (dir / name) ((ClaimFile.render c).replace "rv32im" "rv32i")
    let armPath := dir / "arm.json"
    IO.FS.writeFile armPath (ClaimFile.renderArm Tests.Judge.armClaim)
    let armProof ← Tests.Judge.exportArm (dir / "arm-proof") Tests.Judge.armClaim .equivalent Tests.Judge.armProof
    let memoryCert : Certificate := ⟨.rv32 memoryClaim, .equivalent, none, none, Certificate.thisProgram⟩
    Certificate.write (dir / "memory-cert") memoryCert [] armProof
    let memoryRead ← Certificate.read (dir / "memory-cert")
    let memoryJson ← IO.FS.readFile (dir / "memory-cert" / "certificate.json")
    let armCert : Certificate := ⟨.armv6m Tests.Judge.armClaim, .equivalent, none, none, Certificate.thisProgram⟩
    Certificate.write (dir / "arm-cert") armCert [] armProof
    let armDiffProof ← Tests.Judge.exportArm (dir / "arm-diff-proof") Tests.Judge.armDifference .different Tests.Judge.armDifferentProof
    let armDiff : Certificate := ⟨.armv6m Tests.Judge.armDifference, .different, none,
      some ([(⟨14, by decide⟩, 1#32)], ⟨false, true, false, true⟩), Certificate.thisProgram⟩
    Certificate.write (dir / "arm-diff-cert") armDiff [] armDiffProof
    let memoryChecks := .all [
      check "show describes memory" (memoryShown.2 == 0 && memoryShown.1.contains "4 bytes from a0"),
      check "memory certificate preserves its claim" (match memoryRead.claim with | .rv32 c => c == memoryClaim | _ => false),
      check "memory certificate names the assumptions" (memoryJson.contains "no devices, no other threads")]
    let armChecks := do
      let rechecked ← respond ["recheck", (dir / "arm-cert").toString]
      let different ← respond ["recheck", (dir / "arm-diff-cert").toString]
      let readBack ← Certificate.read (dir / "arm-diff-cert")
      let shown ← respond ["show", armPath.toString]
      let tests ← ([
        ("halfword", ClaimFile.renderArm { Tests.Judge.armClaim with left := [0x4009#16, 0x4770#16] }),
        ("condition", ClaimFile.renderArm { Tests.Judge.armClaim with assume := [] }),
        ("flags", ClaimFile.renderArm { Tests.Judge.armClaim with compareFlags := true })] : List (String × String)).mapM fun (name, claim) => do
          let copy := dir / s!"arm-{name}"
          tamper (dir / "arm-cert") copy "claim.json" fun _ => some claim
          return expect s!"Arm certificate with changed {name}" (← respond ["recheck", copy.toString])
            "rejected" 2 "does not prove this claim"
      let inputs ← ([
        ("an even lr", swap "\"lr\": \"0x00000001\"" "\"lr\": \"0x00000002\"",
          "input does not show a difference"),
        ("two names for lr", swap "\"lr\":" "\"r14\": \"0x00000001\", \"lr\":",
          "input does not show a difference"),
        ("a missing flag", swap "\"N\":" "\"r1\":", "input flag N is missing"),
        ("no input", swap "\"input\":" "\"other\":", "input does not show a difference")] :
          List (String × (String → Option String) × String)).mapM fun (name, change, message) => do
          let copy := dir / s!"arm-diff-{name}"
          tamper (dir / "arm-diff-cert") copy "certificate.json" change
          return expect s!"Arm certificate with {name}" (← respond ["recheck", copy.toString])
            "rejected" 2 message
      return .all <| inputs ++ [memoryChecks, armShown,
        expect "Arm certificate for this claim" (← respond ["recheck", (dir / "arm-cert").toString,
          "--claim", armPath.toString]) "equivalent" 0 "",
        expect "Arm certificate for another claim" (← respond ["recheck", (dir / "arm-diff-cert").toString,
          "--claim", armPath.toString]) "rejected" 2 "The certificate is not for the claim in ",
        expect "Arm certificate for a RISC-V claim" (← respond ["recheck", (dir / "arm-cert").toString,
          "--claim", (dir / "swapped.json").toString]) "rejected" 2 "The certificate is not for the claim in ",
        expect "Arm different certificate rechecks" different "different" 1 "r0 is 0x00000000",
        check "Arm certificate input flags round trip" (readBack.armInput == armDiff.armInput),
        expect "Arm certificate rechecks" rechecked "equivalent" 0 "bx lr",
        check "Arm show decodes" (shown.2 == 0 && shown.1.contains "ands r0, r1")] ++ tests
    let same ← proofOf do (← Workshop.setUp (dir / "same") swapped).try swappedProof 120
    let differs ← proofOf do
      Different.prove (← Workshop.setUp (dir / "differs") orAdd) orAddInput 120
    let productSame ← proofOf do (← Workshop.setUp (dir / "product") product).try productProof 120
    let quotientsDiffer ← proofOf do
      Different.prove (← Workshop.setUp (dir / "quotients") quotients) quotientsInput 120
    let loopProof ← proofOf do
      Different.prove (← Workshop.setUp (dir / "loop-proof") loop) {} 120
    let loopCertificate := do
      let folder := (dir / "loop-certificate").toString
      let made ← respond ["compare", (dir / "loop.json").toString, "--certificate", folder]
        fun _ _ _ => return .different {} loopProof
      let checked ← respond ["recheck", folder]
      return .all [expect "make a loop certificate" made "different" 1 "Certificate:",
        expect "recheck a loop certificate" checked "different" 1 "after the left code"]
    -- good proofs, which say nothing about a processor that does not have the instructions
    let otherProcessor (claim unsupported : String) (proposal : Proposal) (word : String) (code : UInt32) := do
      let path (name : String) := (dir / name).toString
      let folder := path s!"{claim}-certificate"
      let compare (claim : String) (more : List String) :=
        respond (["compare", path claim] ++ more) fun _ _ _ => return proposal
      let made ← compare claim ["--certificate", folder]
      let refused ← compare unsupported ["--certificate", path s!"{claim}-refused"]
      let changed := dir / s!"{claim}-changed"
      tamper folder changed "claim.json" (swap "rv32im" "rv32i")
      return .all [expect s!"{claim} for rv32im" made word code "Certificate: ",
        expect s!"{claim} for rv32i" refused "unknown" 2 "rv32i processors do not have instruction 1 of the left code",
        check s!"{claim} for rv32i leaves no certificate" !(← System.FilePath.pathExists (path s!"{claim}-refused")),
        expect s!"recheck {claim}" (← respond ["recheck", folder, "--claim", path claim]) word code "a0, a0, a1",
        expect s!"recheck {claim} for a claim about rv32i"
          (← respond ["recheck", folder, "--claim", path unsupported]) "rejected" 2 "rv32i processors do not have",
        expect s!"recheck {claim} with rv32i in the certificate"
          (← respond ["recheck", changed.toString]) "rejected" 2 "rv32i processors do not have"]
    let compare (label claim : String) (proposal : Proposal) (word : String) (code : UInt32)
        (mentions : String) : IO Result := do
      let answer ← respond ["compare", (dir / claim).toString] fun _ _ _ => return proposal
      return expect label answer word code mentions
    let real (claim word : String) (code : UInt32) (mentions : String) : IO Result := do
      return expect s!"a real search for {claim}" (← respond ["compare", (dir / claim).toString])
        word code mentions
    let compressed := do
      let folder := dir / "compressed-certificate"
      let made ← respond ["compare", (dir / "compressed.json").toString, "--certificate", folder.toString]
      -- `c.addi a0, 1` for `c.add a0, a1`, and the claim about the 32-bit instructions with the same meaning
      let changed ← [("952e", "0505"), ("\"952e\", \"8082\"", "\"00b50533\", \"8082\"")].zipIdx.mapM
        fun ((old, new), n) => do
          let copy := dir / s!"compressed-changed-{n}"
          tamper folder copy "claim.json" (swap old new)
          return expect s!"a certificate with {new} for {old}" (← respond ["recheck", copy.toString])
            "rejected" 2 "does not prove this claim"
      return .all <| changed ++ [
        expect "16-bit instructions" made "equivalent" 0 "Certificate:",
        expect "a certificate for 16-bit instructions" (← respond ["recheck", folder.toString])
          "equivalent" 0 "8082      ret"]
    -- the claim names memory, and the code does not use it
    let named (claim word : String) (code : UInt32) := do
      let folder := (dir / s!"{claim}-certificate").toString
      let made ← respond ["compare", (dir / claim).toString, "--certificate", folder]
      return .all [expect s!"a search for {claim}" made word code "Certificate:",
        expect s!"a certificate for {claim}" (← respond ["recheck", folder]) word code
          "\nMemory: the code may use these parts, with the registers as they are at the start:\n  4 bytes from a0"]
    let json (name input differences : String) (search : Search := Prove.propose) := do
      let (text, code) ← respond ["compare", (dir / name).toString, "--json"] search
      let fields := (Json.parse text).toOption.bind fun j => do
        let get (key : String) := (j.getObjVal? key).toOption
        return (← get "answer", ← get "input", ← get "differences")
      let expected := do return (toJson "different", ← Json.parse input, ← Json.parse differences)
      return check s!"JSON for a difference: {text}" (code == 1 && fields.isSome && fields == expected.toOption)
    let full := do
      IO.FS.createDirAll (dir / "full" / "something")
      let answer ← respond ["compare", (dir / "swapped.json").toString, "--certificate",
        (dir / "full").toString] fun _ _ _ => throw <| IO.userError "it searched first"
      return expect "a folder that is not empty" answer "error" 3 "is not empty"
    let plain (args : List String) (start : String) : IO Result := do
      let (text, code) ← respond args
      return check s!"{args}: {text}" (code == 0 && text.startsWith start)
    let refused := wrongArguments.map fun (args, message) => do
      return .all [expect s!"{args}" (← respond args) "error" 3 message,
        check s!"{args} with --json" <| (← respond (args ++ ["--json"])).1.startsWith
          "{\"answer\":\"error\",\"reason\":"]
    sideBySide <| [
      compare "the same" "swapped.json" (.equivalent same) "equivalent" 0
        "Proof accepted by: Lean default, ",
      compare "a difference" "orAdd.json" (.different orAddInput differs) "different" 1
        ("\nWith a0 = 0x00000001, a1 = 0x00000003, all other registers 0:\n" ++
          "  a0 is 0x00000003 after the left code and 0x00000004 after the right code\n"),
      compare "an input that shows nothing is not shown" "orAdd.json" (.different {} differs)
        "unknown" 2 "The proposed input does not show a difference within 4096 steps.",
      compare "a nonzero zero register is not shown" "orAdd.json"
        (.different { registers := orAddInput.registers ++ [(0#5, 1#32)] } differs)
        "unknown" 2 "The proposed input does not show a difference within 4096 steps.",
      compare "a return address that is not a multiple of four is not shown" "orAdd.json"
        (.different { registers := (1#5, 2#32) :: orAddInput.registers } differs)
        "unknown" 2 "The proposed input does not show a difference within 4096 steps.",
      compare "the proof of a difference for the same" "orAdd.json" (.equivalent differs)
        "unknown" 2 "The search came up with a proof, but it does not prove this claim",
      compare "a proof for another claim" "orAdd.json" (.equivalent same) "unknown" 2
        "The search came up with a proof, but it does not prove this claim",
      compare "no proof" "swapped.json" (.none "for a reason") "unknown" 2 "for a reason",
      compare "no claim file" "missing.json" (.equivalent same) "error" 3 "missing.json",
      real "swapped.json" "equivalent" 0 "",
      real "orAdd.json" "different" 1 " after the left code and ",
      real "withinLimit.json" "equivalent" 0 "Proof accepted by: Lean default, ",
      real "misaligned.json" "unknown" 2 <| "With ra = 0x00000002, all other registers 0, the results differ, " ++
        "but that does not count, because a return address is not a multiple of four.",
      real "middle.json" "unknown" 2 "",
      real "unsupported.json" "unknown" 2 "02b50533",
      real "endless.json" "unknown" 2
        "With a0 = 0x00000001, all other registers 0, the left code does not return within 4096 steps",
      real "stuck.json" "unknown" 2 <| "With a0 = 0x00000001, all other registers 0, " ++
        "the right code gets to instruction 2, 00000073, which the model does not cover.",
      real "sometimes.json" "unknown" 2 <| "With a0 = 0x00000001, all other registers 0, " ++
        "the left code gets to instruction 2, 02b50533, which multiplies or divides numbers that depend on the " ++
        "input. Matchmark cannot prove that such code does the same.",
      real "product.json" "unknown" 2 "the left code gets to instruction 1, 02b50533, which multiplies or divides",
      named "named.json" "equivalent" 0, named "named-differs.json" "different" 1,
      real "loads.json" "unknown" 2 <| "With sp = 0x00002020, a0 = 0x00000001, all other registers 0, all memory 0, " ++
        "the left code gets to instruction 2, 00052503, which loads from the four bytes at a0, and no condition " ++
        "says that this is a multiple of 4.",
      real "quotients.json" "different" 1 " after the left code and ",
      real "memory.json" "equivalent" 0 "every input with a0 a multiple of 4",
      real "apart.json" "unknown" 2 <| "The claim is about every input with no byte in both the 4 bytes from a0 and " ++
        "the 4 bytes from a1. A proof uses this condition only to tell which loads and stores cannot reach the " ++
        "same bytes, and the search for one ended with an input that breaks it: ",
      real "stack.json" "different" 1
        ("\nWith sp = 0x00001010, s0 = 0x00000001, a0 = 0x0000100c, all other registers 0, all memory 0:\n" ++
          "  memory at 0x0000100c is 01 after the left code and 00 after the right code\n"),
      real "frame.json" "unknown" 2 <| ". A run with it shows no difference. The four bytes at sp - 8 have to be " ++
        "the same at the end, because no condition says that they are apart from the 4 bytes from a0.",
      otherProcessor "product.json" "unsupported.json" (.equivalent productSame) "equivalent" 0,
      otherProcessor "quotients.json" "unsupported-quotients.json"
        (.different quotientsInput quotientsDiffer) "different" 1,
      plain ["show", (dir / "product.json").toString] "Left:\n  02b50533  mul a0, a0, a1\n",
      do
        let (text, code) ← respond ["show", (dir / "unsupported.json").toString]
        return check s!"show for rv32i: {text}" (code == 0 && text.contains "\nNo verdict: rv32i processors"),
      do
        let (text, code) ← respond ["compare", (dir / "unsupported.json").toString, "--markdown"]
        return check s!"Markdown for rv32i: {text}" (code == 2 && text.startsWith "## Matchmark: unknown\n" &&
          text.contains "rv32i processors do not have instruction 1 of the left code" &&
          text.contains "mul a0, a0, a1"),
      do
        -- `addi a0, a0, 1` many times, and a last instruction that differs
        let long (last : RV32.Word) : List RV32.Word := .replicate 5000 0x00150513#32 ++ [last]
        -- `beqz a0, 8; j .; li a0, result`
        let sometimes (result : RV32.Word) := [0x00050463#32, 0x0000006f#32, 0x00000513#32 ||| result <<< 20]
        let shown := [("a0", "0x00000001", "0x00000002")]
        return .all [
          check "long code without branches needs no limit" <|
            differences (claim (long 0x00150513#32) (long 0x00250513#32)) {} ==
              [("a0", "0x00001389", "0x0000138a")],
          check "4096 steps are within the limit" (differences Tests.Different.lastStep {} == shown),
          check "4097 steps are not" (differences Tests.Different.oneStepTooMany {} == []),
          check "an input that gets to the end" (differences (claim (sometimes 1) (sometimes 2)) {} == shown),
          check "an input that never does" <|
            differences (claim (sometimes 1) (sometimes 2)) { registers := [(10#5, 1#32)] } == []],
      json "orAdd.json" "{\"a0\": \"0x00000001\", \"a1\": \"0x00000003\"}"
        "[{\"place\": \"a0\", \"left\": \"0x00000003\", \"right\": \"0x00000004\"}]"
        fun _ _ _ => return .different orAddInput differs,
      json "copy.json" ("{\"a0\": \"0x00001000\", \"a1\": \"0x00002000\", " ++
          "\"memory\": {\"0x00001000\": \"01 00 00 00\"}}")
        "[{\"place\": \"memory at 0x00001000\", \"left\": \"00\", \"right\": \"01\"}]",
      full, compressed, loopCertificate, armChecks, armSearch dir,
      plain ["show", (dir / "swapped.json").toString] "Left:\n  00b50533  add a0, a0, a1\n",
      plain ["--help"] "Matchmark finds out ",
      plain ["--version"] "matchmark 0.1.0 with leanprover/lean4:v4.37.1\n",
      buildCommands, buildProofs dir, outputs dir,
      certificates dir same differs, markdown dir same differs, withCalls dir same] ++ refused

end Tests.Cli
