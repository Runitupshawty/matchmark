/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Builds
import Tests.Suite

namespace Tests.Builds
open Matchmark

/-- Exercises the streaming run with controlled answers. -/
def claimRuns : IO Result := IO.FS.withTempDir fun dir => do
  let old : System.FilePath := "Tests/data/elf-claims-old.elf"
  let new : System.FilePath := "Tests/data/elf-claims-new.elf"
  let expectedClaim ← Elf.claim old new "clear"
  let run (folder : System.FilePath) (words : List String) := do
    let events ← IO.mkRef ([] : List String)
    let count ← IO.mkRef 0
    let ask (path : System.FilePath) := do
      events.modify (· ++ ["ask:" ++ path.fileName.getD ""])
      let i ← count.get
      count.set (i + 1)
      return (words[i]?.getD "unknown", ["reason", "second\nthird"])
    let say (line : String) := events.modify (· ++ [line])
    let report ← Builds.answer old new folder ask say
    return (report.code, ← events.get)
  let folder := dir / "answers"
  let (code, lines) ← run folder ["equivalent", "unknown", "different"]
  let expected := [
    "ask:clear.json", s!"changed, equivalent         clear  ({folder / "clear.json"})",
    "only in new                 extra", "same code                   main",
    "ask:parse.json", s!"changed, unknown            parse  ({folder / "parse.json"})",
    "    reason", "    second", "    third", "ask:sum.json",
    s!"changed, different          sum  ({folder / "sum.json"})", "    reason", "    second", "    third",
    "data is the same"]
  let saved ← IO.FS.readFile (folder / "clear.json")
  let expectedFor (folder : System.FilePath) (words : List String) := Id.run do
    let mut result := []
    for (name, word) in [("clear", words[0]!), ("parse", words[1]!), ("sum", words[2]!)] do
      if name == "parse" then
        result := result ++ ["only in new                 extra", "same code                   main"]
      let label := "changed, " ++ word
      result := result ++ ["ask:" ++ name ++ ".json", label ++
        String.ofList (List.replicate (28 - label.length) ' ') ++ name ++ s!"  ({folder / (name ++ ".json")})"]
      if word != "equivalent" then result := result ++ ["    reason", "    second", "    third"]
    return result ++ ["data is the same"]
  let errorWords := ["unknown", "error", "unknown"]
  let unknownWords := ["equivalent", "unknown", "equivalent"]
  let priorityWords := ["different", "error", "unknown"]
  let (errorCode, errorLines) ← run (dir / "errors") errorWords
  let (unknownCode, unknownLines) ← run (dir / "unknown") unknownWords
  let (priorityCode, priorityLines) ← run (dir / "priority") priorityWords
  let emptyLines ← IO.mkRef ([] : List String)
  let table : System.FilePath := "Tests/data/elf-table.elf"
  let zeroReport ← Builds.answer table table (dir / "zero") (fun _ => pure ("error", []))
    (fun line => emptyLines.modify (· ++ [line]))
  let zeroLines ← emptyLines.get
  let full := dir / "full"
  IO.FS.createDirAll full
  IO.FS.writeFile (full / "keep") "unchanged"
  let tryFolder (path : System.FilePath) := do
    let said ← IO.mkRef ([] : List String)
    let result ← (Builds.answer old new path (fun _ => pure ("unknown", []))
      (fun line => said.modify (· ++ [line]))).toBaseIO
    let named := match result with | .error e => e.toString.startsWith s!"{path}: " | .ok _ => false
    return (named && (← said.get).isEmpty)
  let fullError ← tryFolder full
  let contents ← IO.FS.readFile (full / "keep")
  let file := dir / "file"
  IO.FS.writeFile file "unchanged"
  let fileError ← tryFolder file
  let fileContents ← IO.FS.readFile file
  let blocked := dir / "blocked"
  IO.FS.createDirAll blocked
  let id ← IO.Process.output { cmd := "id", args := #["-u"] }
  let permissions ← (do
    if id.stdout.trimAscii.toString == "0" then return true
    let _ ← IO.Process.output { cmd := "chmod", args := #["555", blocked.toString] }
    let failed ← tryFolder blocked
    let _ ← IO.Process.output { cmd := "chmod", args := #["755", blocked.toString] }
    return failed && (← blocked.readDir).isEmpty : IO Bool)
  let badFile ← (Builds.answer old file (dir / "bad-input") (fun _ => pure ("unknown", []))
    (fun _ => pure ())).toBaseIO
  let badNamed := match badFile with | .error e => e.toString.startsWith s!"{file}: " | .ok _ => false
  let badMade ← (dir / "bad-input").pathExists
  let raceDir := dir / "race"
  let race ← (Builds.answer old new raceDir (fun _ => do
    IO.FS.writeFile (raceDir / "parse.json") "keep"
    return ("equivalent", [])) (fun _ => pure ())).toBaseIO
  let raceContents ← IO.FS.readFile (raceDir / "parse.json")
  let raceRefused := match race with | .error _ => true | .ok _ => false
  let said ← IO.mkRef ([] : List String)
  let noClaimReport ← Builds.answer "Tests/data/elf-calls-old.elf" "Tests/data/elf-calls-new.elf" (dir / "no-claim")
    (fun _ => pure ("equivalent", [])) (fun line => said.modify (· ++ [line]))
  let noClaimLines ← said.get
  let noClaimFiles := (← (dir / "no-claim").readDir).toList.map (·.fileName) |>.mergeSort (· ≤ ·)
  return .all [
    check "streamed lines and call order" (code == 1 && lines == expected),
    check "written claim content" (saved == expectedClaim),
    check "error exit and lines" (errorCode == 3 && errorLines == expectedFor (dir / "errors") errorWords),
    check "unknown exit and lines" (unknownCode == 2 && unknownLines == expectedFor (dir / "unknown") unknownWords),
    check "difference takes precedence" (priorityCode == 1 &&
      priorityLines == expectedFor (dir / "priority") priorityWords),
    check "same build exit and lines" (zeroReport.code == 0 && zeroLines ==
      ["same code                   add_table", "data is the same"]),
    check "nonempty folder refused before output" (fullError && contents == "unchanged"),
    check "file refused before output" (fileError && fileContents == "unchanged"),
    check "an unreadable program is named and no folder is made" (badNamed && !badMade),
    check "a new file is never overwritten" (raceRefused && raceContents == "keep"),
    check "unwritable folder refused before output" permissions,
    check s!"claim failure continues without a file: {noClaimLines}" (noClaimReport.code == 2 &&
      noClaimFiles == ["helped.json", "no_code.json", "other_call.json", "outside_call.json", "pair.json",
        "tail.json", "uneven.json"] &&
      noClaimLines.contains ("changed, no claim           nowhere: Tests/data/elf-calls-old.elf: " ++
        "the call at 0x000011fc leads to 0x0000124c, where no function begins"))]

/-- `rare.cold` is a part of `rare`. The changed bytes are in `elf-calls-old.elf`, where offsets and addresses are equal. -/
private def parts : IO Result := IO.FS.withTempDir fun dir => do
  let bytes ← IO.FS.readBinFile "Tests/data/elf-calls-old.elf"
  let word (at_ value : Nat) (bytes : ByteArray) := (List.range 4).foldl (init := bytes) fun bytes i =>
    bytes.set! (at_ + i) (value / 256 ^ i).toUInt8
  -- another name for the symbol with this one, as long as it
  let rename (old new : String) (bytes : ByteArray) : ByteArray :=
    let bytesOf (name : String) := ("\x00" ++ name ++ "\x00").toUTF8
    match (List.range bytes.size).find? fun i => bytes.extract i (i + old.length + 2) == bytesOf old with
    | some i => bytes.extract 0 i ++ bytesOf new ++ bytes.extract (i + old.length + 2) bytes.size
    | none => bytes
  let states (a b : ByteArray) (names : List String) : List (Option Builds.State) :=
    let found := (do Builds.functions (← Elf.File.read a) (← Elf.File.read b) : Elf.Parse _).toOption.getD []
    names.map fun name => found.lookup name
  let both := ["rare", "rare.cold"]
  let part : Option Builds.State := some (.part "rare")
  -- `addi a0,a1,1` for `mv a0,a1`, and `ecall` in its place
  let changed := word 0x1004 0x00158513 bytes
  let system := word 0x1004 0x00000073 bytes
  -- `outside_call` jumps to the part, or into it, and `other_call` calls it
  let jumped := word 0x11f0 0xe11ff06f bytes
  let inside := word 0x11f0 0xe15ff06f bytes
  let called := word 0x11e0 0xe21ff0ef bytes
  let otherOwner := rename "rare" "care" bytes
  let otherPart := rename "rare.cold" "rare_cold" bytes
  let case (label : String) (a b : ByteArray) (names : List String) (want : List (Option Builds.State)) :=
    let got := states a b names
    check s!"{label}: {repr got}" (got == want)
  let old := dir / "old.elf"
  let new := dir / "new.elf"
  IO.FS.writeBinFile old bytes
  IO.FS.writeBinFile new changed
  let run (folder answer : String) : IO Builds.Report :=
    Builds.answer old new (dir / folder) (fun _ => pure (answer, [])) (fun _ => pure ())
  let report ← run "claims" "equivalent"
  let files := (← (dir / "claims").readDir).toList.map (·.fileName)
  let claim ← IO.FS.readFile (dir / "claims" / "rare.json")
  let line := "part of a function          rare.cold: belongs to rare"
  let clean : Builds.Comparison := ⟨[("rare", .same), ("rare.cold", .part "rare")], .ok [], []⟩
  let changedOnce : Builds.Comparison := { clean with functions := [("rare", .changed), ("rare.cold", .part "rare")] }
  return .all [
    case "nothing changed" bytes bytes both [some .same, part],
    case "a changed part" bytes changed both [some .changed, part],
    case "a part that is not covered" system system both
      [some (.uncovered "rare.cold: the model does not cover instruction 2, 00000073"), part],
    case "a part in one file" bytes otherPart (both ++ ["rare_cold"]) [some .changed, part, some .onlyNew],
    case "a part in the other file" otherPart bytes (both ++ ["rare_cold"]) [some .changed, part, some .onlyOld],
    -- these lead there from another function, so the part means something alone
    case "a jump from another function" jumped jumped both [some .same, some .same],
    case "a jump into the middle" inside inside both [some .same, some .same],
    case "a call from another function" called called both [some .same, some .same],
    case "a jump in one file" bytes jumped both [some .same, some .same],
    -- the function of the part has another name, in both files or in one
    case "no function" otherOwner otherOwner ["care", "rare.cold"] [some .same, some .same],
    case "no function in one file" bytes otherOwner ["care", "rare", "rare.cold"]
      [some .onlyNew, some .onlyOld, some (.uncovered "instruction 4, 2100006f, leads out of the function")],
    check s!"one claim, about the function: {files}" (files == ["rare.json"]),
    check "the claim has the changed part" (claim.contains "00158513"),
    check "text" (report.text.contains line),
    check "Markdown" (report.markdown.contains "### part of a function\n\n```\nrare.cold: belongs to rare\n```"),
    check "JSON" (report.json.contains
      "{\"category\":\"part of a function\",\"name\":\"rare.cold\",\"reason\":\"belongs to rare\"}"),
    check "a part does not count in the exit code" (clean.code == 0 && Builds.exitCode clean [] == 0 &&
      changedOnce.code == 2 && Builds.exitCode changedOnce [("rare", .equivalent)] == 0 &&
      Builds.exitCode changedOnce [("rare", .unknown)] == 2)]

/-- What a run with these rules writes for each changed function, or the message and whether it did anything. -/
private def claimsWith (dir : System.FilePath) (tag : String) (rules : Option String) :
    IO (Except String (List String)) := do
  let file ← rules.mapM fun text => do
    let file := dir / s!"{tag}.rules.json"
    IO.FS.writeFile file text
    pure file
  let folder := dir / tag
  let said ← IO.mkRef false
  let result ← (Builds.answer "Tests/data/elf-claims-old.elf" "Tests/data/elf-claims-new.elf" folder
    (fun _ => do said.set true; return ("unknown", [])) (fun _ => said.set true) file).toBaseIO
  match result with
  | .ok _ => return .ok (← ["clear", "parse", "sum"].mapM fun name => IO.FS.readFile (folder / s!"{name}.json"))
  | .error e =>
    let quiet := !(← said.get) && !(← folder.pathExists)
    return .error (if quiet then e.toString else "something was done before: " ++ e.toString)

/-- The claims that rules give, in full, and the rules that are refused. -/
private def rulesRuns : IO Result := IO.FS.withTempDir fun dir => do
  let old : System.FilePath := "Tests/data/elf-claims-old.elf"
  let new : System.FilePath := "Tests/data/elf-claims-new.elf"
  let standard ← ["clear", "parse", "sum"].mapM (Elf.claim old new)
  -- the claims as `matchmark claim` writes them, with the lines from `mayDiffer` on replaced
  let claim (left right : List String) (format : Nat) (assume mayDiffer memory : Option (List String)) :=
    let list (key : String) (items : List String) :=
      if items.isEmpty then s!"\"{key}\": []" else s!"\"{key}\": [{", ".intercalate items}]"
    let fields := [("assume", assume), ("format", some [toString format]), ("left", some (left.map (s!"\"{·}\""))),
      ("mayDiffer", mayDiffer), ("memory", memory), ("processor", some ["\"rv32i\""]),
      ("right", some (right.map (s!"\"{·}\"")))]
    let j := "{" ++ ",".intercalate (fields.filterMap fun (key, items) => items.map fun items =>
      if key == "format" || key == "processor" then s!"\"{key}\": {items.head!}" else list key items) ++ "}"
    (Lean.Json.parse j).map (·.pretty ++ "\n") |>.toOption.getD j
  let clear := claim ["00150513", "00008067"] ["00150513", "00050513", "00008067"]
  let parse := claim ["00052503", "00008067"] ["00052503", "00150513", "00008067"]
  let sum := claim ["00150513", "00008067"] ["00250513", "00008067"]
  let usual := ["\"a1-a7\"", "\"t0-t6\""]
  let a0 := "{\"register\": \"a0\", \"below\": \"0x00000010\"}"
  let a1 := "{\"register\": \"a1\", \"equals\": \"0x00000007\"}"
  let aligned := "{\"register\": \"a0\", \"multipleOf\": 4}"
  let part (name reg : String) (size : Nat) (access : String) (offset : Int) := "{\"name\": \"" ++ name ++
    "\", \"at\": \"" ++ reg ++ "\", \"bytes\": " ++ toString size ++ ", \"access\": \"" ++ access ++
    "\", \"offset\": " ++ toString offset ++ "}"
  -- global fields; `sum` replaces two of them and takes the third; `parse` replaces the third
  let global ← claimsWith dir "global" (some
    "{\"all\": {\"mayDiffer\": [\"t0\"], \"assume\": [{\"register\": \"a0\", \"below\": \"16\"}]}}")
  let mixed ← claimsWith dir "mixed" (some ("{\"all\": {\"mayDiffer\": [\"t0\"], " ++
    "\"assume\": [{\"register\": \"a0\", \"below\": \"16\"}]}, \"functions\": {" ++
    "\"sum\": {\"mayDiffer\": [\"a0-a1\"], \"assume\": [{\"register\": \"x11\", \"equals\": \"7\"}]}, " ++
    "\"parse\": {\"memory\": [{\"name\": \"in\", \"at\": \"a0\", \"bytes\": 4, \"access\": \"read\"}]}, " ++
    "\"main\": {\"mayDiffer\": []}, \"extra\": {}}}"))
  -- an empty list replaces; fields that no rule gives stay as `matchmark claim` writes them
  let omitted ← claimsWith dir "omitted" (some ("{\"functions\": {" ++
    "\"clear\": {\"mayDiffer\": []}, \"sum\": {\"assume\": [{\"register\": \"a0\", \"multipleOf\": 4}]}}}"))
  let apart ← claimsWith dir "apart" (some ("{\"all\": {\"memory\": [" ++
    "{\"name\": \"x\", \"at\": \"a0\", \"bytes\": 4, \"access\": \"read\"}, " ++
    "{\"name\": \"y\", \"at\": \"sp\", \"bytes\": 8, \"access\": \"scratch\", \"offset\": -8}], " ++
    "\"assume\": [{\"apart\": [\"x\", \"y\"]}]}, \"functions\": {\"sum\": {\"memory\": [], \"assume\": []}, \"parse\": {\"mayDiffer\": []}}}"))
  let parts := [part "part1" "a0" 4 "read" 0, part "part2" "sp" 8 "scratch" (-8)]
  let apartRule := ["{\"apart\": [\"part1\", \"part2\"]}"]
  let narrow ← claimsWith dir "narrow" (some
    "{\"functions\": {\"sum\": {\"assume\": [{\"register\": \"a0\", \"signed\": 8}]}}}")
  let none ← claimsWith dir "none" Option.none
  let empty ← claimsWith dir "empty" (some "{}")
  let emptyObjects ← claimsWith dir "empty-objects" (some "{\"all\": {}, \"functions\": {\"sum\": {}}}")
  let refusals : List (String × String) := [
    ("{", "this is not valid JSON: "),
    ("[]", "an object is needed here"),
    ("{\"every\": {}}", "unknown key 'every'"),
    ("{\"all\": [], \"functions\": {}}", "all: an object is needed here"),
    ("{\"functions\": []}", "functions: an object is needed here"),
    ("{\"all\": {\"left\": []}}", "all: unknown key 'left'"),
    ("{\"all\": {\"mayDiffer\": \"a0\"}}", "all: mayDiffer: a list is needed here"),
    ("{\"all\": {\"mayDiffer\": [\"q0\"]}}", "all: mayDiffer: entry 1: unknown register 'q0'"),
    ("{\"all\": {\"assume\": [{\"register\": \"a0\"}]}}",
      "all: assume: entry 1: exactly one of the keys 'equals' and 'below' is needed"),
    ("{\"all\": {\"memory\": [{\"name\": \"x\", \"at\": \"a0\", \"bytes\": 0, \"access\": \"read\"}]}}",
      "all: memory: entry 1: bytes must be a whole number from 1 to 4294967296"),
    ("{\"all\": {\"assume\": [{\"apart\": [\"x\", \"y\"]}]}}", "all: assume: entry 1: unknown part 'x'"),
    ("{\"functions\": {\"nope\": {}}}", "functions: nope: neither program has a function of this name"),
    ("{\"functions\": {\"sum\": 1}}", "functions: sum: an object is needed here"),
    ("{\"functions\": {\"sum\": {\"compareFlags\": true}}}", "functions: sum: unknown key 'compareFlags'"),
    ("{\"functions\": {\"main\": {\"assume\": 1}}}", "functions: main: assume: a list is needed here"),
    ("{\"functions\": {\"sum\": {}, \"sum\": {}}}", "duplicate object key \"sum\""),
    ("{\"all\": {\"memory\": [{\"name\": \"x\", \"at\": \"a0\", \"bytes\": 4, \"access\": \"read\"}, " ++
      "{\"name\": \"y\", \"at\": \"a1\", \"bytes\": 4, \"access\": \"read\"}], " ++
      "\"assume\": [{\"apart\": [\"x\", \"y\"]}]}, \"functions\": {\"sum\": {\"memory\": []}}}",
      "functions: sum: with `assume` of `all`: assume: entry 1: unknown part 'x'")]
  -- mistakes with `addMemory`
  let x := "{\"name\": \"x\", \"at\": \"a0\", \"bytes\": 4, \"access\": \"read\"}"
  let table := "{\"name\": \"table\", \"at\": \"a1\", \"bytes\": 4, \"access\": \"read\", \"holds\": [\"1\"]}"
  let refusals := refusals ++ [
    ("{\"all\": {\"addMemroy\": []}}", "all: unknown key 'addMemroy'"),
    ("{\"all\": {\"addMemory\": {}}}", "all: addMemory: a list is needed here"),
    ("{\"all\": {\"addMemory\": [{\"name\": \"x\", \"at\": \"a0\", \"byte\": 4, \"access\": \"read\"}]}}",
      "all: addMemory: entry 1: unknown key 'byte'"),
    ("{\"all\": {\"addMemory\": [{\"name\": \"x\", \"at\": \"a0\", \"bytes\": 4, \"access\": \"read\", " ++
      "\"holds\": [\"1\"]}]}}", "all: addMemory: entry 1: rules do not take `holds`"),
    (s!"\{\"all\": \{\"memory\": [{x}, {table}]}}", "all: memory: entry 2: rules do not take `holds`"),
    (s!"\{\"functions\": \{\"sum\": \{\"memory\": [{table}]}}}",
      "functions: sum: memory: entry 1: rules do not take `holds`"),
    (s!"\{\"all\": \{\"addMemory\": [{x}, {x}]}}", "all: addMemory: entry 2: part name 'x' is used twice"),
    (s!"\{\"all\": \{\"memory\": [{x}], \"addMemory\": [{x}]}}",
      "all: addMemory: entry 1: part name 'x' is used twice"),
    (s!"\{\"all\": \{\"addMemory\": [{x}]}, \"functions\": \{\"sum\": \{\"memory\": [{x}]}}}",
      "functions: sum: addMemory: entry 1: part name 'x' is used twice"),
    -- the frame has no name in the rules
    (s!"\{\"all\": \{\"addMemory\": [{x}], \"assume\": [\{\"apart\": [\"x\", \"stack\"]}]}}",
      "all: assume: entry 1: unknown part 'stack'")]
  let refused ← refusals.zipIdx.mapM fun ((rules, message), i) => do
    let tag := s!"refused-{i}"
    let got ← claimsWith dir tag (some rules)
    let file := s!"{dir / s!"{tag}.rules.json"}: "
    return check s!"refused {rules}: {repr got}" (match got with
      | .error e => e.startsWith file && ((e.drop file.length).startsWith message || e.contains message)
      | .ok _ => false)
  let missing ← (Builds.answer old new (dir / "missing") (fun _ => pure ("unknown", [])) (fun _ => pure ())
    (some (dir / "no-rules.json"))).toBaseIO
  let is (label : String) (got : Except String (List String)) (want : List String) :=
    check s!"{label}: {repr got}" (got.toOption == some want)
  -- the processor of these files has more than the code of the claim shows, and it stays
  let multiplying : System.FilePath := "Tests/data/elf-m.o"
  let compressed : System.FilePath := "Tests/data/elf-mac.o"
  IO.FS.writeFile (dir / "processor.rules.json") "{\"all\": {\"mayDiffer\": []}}"
  let _ ← Builds.answer multiplying compressed (dir / "processor") (fun _ => pure ("unknown", [])) (fun _ => pure ())
    (some (dir / "processor.rules.json"))
  let kept ← IO.FS.readFile (dir / "processor" / "example.json")
  let plain ← Elf.claim multiplying compressed "example"
  let but := (Lean.Json.parse plain).map fun j => (j.setObjVal! "mayDiffer" (Lean.Json.arr #[])).pretty ++ "\n"
  return .all <| refused ++ [
    check s!"rules keep the processor and the code\n{kept}" (but.toOption == some kept &&
      plain.contains "\"rv32imc\""),
    is "claims without rules are those of `matchmark claim`" none standard,
    is "empty rules change nothing" empty standard,
    is "empty objects change nothing" emptyObjects standard,
    is "global rules" global [
      clear 1 (some [a0]) (some ["\"t0\""]) Option.none,
      parse 1 (some [a0]) (some ["\"t0\""]) Option.none,
      sum 1 (some [a0]) (some ["\"t0\""]) Option.none],
    is "a field of a function replaces that of all" mixed [
      clear 1 (some [a0]) (some ["\"t0\""]) Option.none,
      parse 2 (some [a0]) (some ["\"t0\""]) (some [part "part1" "a0" 4 "read" 0]),
      sum 1 (some [a1]) (some ["\"a0\"", "\"a1\""]) Option.none],
    is "what no rule gives stays" omitted [
      clear 1 Option.none (some []) Option.none,
      parse 1 Option.none (some usual) Option.none,
      sum 2 (some [aligned]) (some usual) Option.none],
    is "a small signed number" narrow [
      clear 1 Option.none (some usual) Option.none,
      parse 1 Option.none (some usual) Option.none,
      sum 2 (some ["{\"register\": \"a0\", \"signed\": 8}"]) (some usual) Option.none],
    is "memory and apart" apart [
      clear 2 (some apartRule) (some usual) (some parts),
      parse 2 (some apartRule) (some []) (some parts),
      sum 1 (some []) (some usual) Option.none],
    check "a missing rules file is named and no folder is made" ((match missing with
      | .error e => e.toString.startsWith s!"{dir / "no-rules.json"}: "
      | .ok _ => false) && !(← (dir / "missing").pathExists))]

/-- What rules do to the claims about functions that call others. -/
private def rulesWithCalls : IO Result := IO.FS.withTempDir fun dir => do
  let old : System.FilePath := "Tests/data/elf-calls-old.elf"
  let new : System.FilePath := "Tests/data/elf-calls-new.elf"
  -- the claims that a run with these rules writes, and the lines about functions without one
  let run (tag : String) (rules : Option String) (old : System.FilePath := old) :
      IO (List (String × Except String Calls.Claim) × List String) := do
    let file := dir / s!"{tag}.rules.json"
    if let some text := rules then IO.FS.writeFile file text
    let lines ← IO.mkRef #[]
    discard <| Builds.answer old new (dir / tag) (fun _ => pure ("unknown", []))
      (fun line => lines.modify (·.push line)) (rules.map fun _ => file)
    let claims ← ["helped", "tail", "uneven"].mapM fun name => do
      let path := dir / tag / s!"{name}.json"
      if !(← path.pathExists) then return (name, .error "no claim")
      match (← ClaimFile.loadAny path).claim with
      | .calls claim => return (name, .ok claim)
      | _ => return (name, .error "a claim without calls")
    return (claims, (← lines.get).toList.filter (·.contains "no claim"))
  let regs (rs : List RV32.Reg) := " ".intercalate (rs.map ClaimFile.regName)
  let said (f : Calls.Function) : String :=
    let parts := f.memory.map fun p => s!"{ClaimFile.regName p.reg}{p.offset.toInt}:{p.size}:" ++
      (match p.use with | .read => "read" | .write => "write" | .fill => "fill" | .scratch => "scratch")
    let conds := f.assume.map fun
      | .apart a b => s!"{ClaimFile.regName a.reg} apart {ClaimFile.regName b.reg}"
      | cond => Show.condition cond
    s!"{f.name}({regs f.args}|{regs f.mayRead}) -> {regs f.results}, {f.stack}, {parts}, {conds}"
  let all (claims : List (String × Except String Calls.Claim)) := claims.map fun (name, claim) =>
    match claim with | .ok c => said c.function | .error e => s!"{name}: {e}"
  let is (label rules : String) (want : List String) (without : List String := []) (old := old) : IO Result := do
    let (claims, lines) ← run label (some rules) old
    -- `nowhere` never gets a claim
    let lines := lines.filter (!·.contains "nowhere")
    return check s!"calls and rules, {label}: {all claims} {lines}" (all claims == want && lines == without)
  let (plain, _) ← run "none" none
  let (empty, _) ← run "empty" (some "{\"all\": {}}")
  let (changed, _) ← run "changed" (some "{\"all\": {\"mayDiffer\": [\"a2-a7\", \"t0-t6\"]}}")
  let code (claims : List (String × Except String Calls.Claim)) := claims.map fun (_, claim) =>
    claim.toOption.map fun (c : Calls.Claim) => (c.left, c.right)
  let called (claims : List (String × Except String Calls.Claim)) := claims.map fun (_, claim) =>
    claim.toOption.map fun (c : Calls.Claim) => c.calls.map said
  let b := "{\"name\": \"b\", \"at\": \"a0\", \"bytes\": 4, \"access\": \"write\"}"
  let c := "{\"name\": \"c\", \"at\": \"a1\", \"bytes\": 8, \"offset\": -8, \"access\": \"read\"}"
  -- the first instruction of `tail` becomes `lw a0, 0(sp)`, an argument on the stack
  let stack := dir / "stack.elf"
  let bytes ← IO.FS.readBinFile old
  IO.FS.writeBinFile stack <| [0x03, 0x25, 0x01, 0x00].zipIdx.foldl (fun b (x, i) => b.set! (0x11b8 + i) x) bytes
  let others := ["helped(a0|) -> a0, 48, [], []", "uneven(a0 a1|) -> a0, 32, [], []"]
  return .all [
    ← is "an argument on the stack stays" "{\"all\": {}}"
      (others.insertIdx 1 "tail(a0|) -> a0, 16, [sp0:4:scratch], []") (old := stack),
    ← is "memory in place of an argument on the stack" s!"\{\"functions\": \{\"tail\": \{\"memory\": [{c}]}}}"
      (others.insertIdx 1 "tail(a0|) -> a0, 16, [a1-8:8:read], []") (old := stack),
    check "empty rules change no claim with calls" (all plain == all empty && called plain == called empty &&
      code plain == code empty),
    check "rules keep the code of a claim with calls" (code plain == code changed),
    -- `helped` returns what these two leave in `a1`, which can be what it was before
    check s!"a result of a called function: {called changed}" ((called changed)[0]? ==
      some (some ["g(a0|a1) -> a0 a1, 16, [], []", "seven(|a1) -> a0 a1, 0, [], []"])),
    ← is "results" ("{\"all\": {\"mayDiffer\": [\"a2-a7\", \"t0-t6\"]}, " ++
        "\"functions\": {\"tail\": {\"mayDiffer\": [\"zero\", \"ra\", \"a0-a7\", \"t0-t5\"]}, " ++
        "\"uneven\": {\"mayDiffer\": [\"a0-a7\", \"t0-t6\"]}}}") [
      "helped(a0 a1|) -> a0 a1, 48, [], []", "tail(a0 t6|) -> t6, 16, [], []",
      "uneven(a0 a1|) -> , 32, [], []"],
    ← is "kept registers" ("{\"functions\": {\"helped\": {\"mayDiffer\": [\"a1-a7\", \"s1\"]}, " ++
        "\"tail\": {\"mayDiffer\": [\"sp\"]}}}")
      ["helped: no claim", "tail: no claim", "uneven(a0 a1|) -> a0, 32, [], []"]
      ["changed, no claim           helped: the rules let s1 differ, and a function that calls others has to keep it",
        "changed, no claim           tail: the rules let sp differ, and a function that calls others has to keep it"],
    ← is "parts" (s!"\{\"all\": \{\"addMemory\": [{b}, {c}], \"assume\": [\{\"apart\": [\"b\", \"c\"]}, " ++
        "{\"register\": \"a0\", \"multipleOf\": 4}]}, \"functions\": {\"tail\": {\"assume\": []}, " ++
        s!"\"uneven\": \{\"memory\": [{c}], \"addMemory\": [], \"assume\": []}}}") [
      "helped(a0|) -> a0, 48, [a00:4:write, a1-8:8:read], [a0 apart a1, a0 a multiple of 4]",
      "tail(a0|) -> a0, 16, [a00:4:write, a1-8:8:read], []",
      "uneven(a0 a1|) -> a0, 32, [a1-8:8:read], []"]]

/-- What `addMemory` gives: `kept` has a stack frame, and `leaf` has none. -/
private def addedRuns : IO Result := IO.FS.withTempDir fun dir => do
  let old : System.FilePath := "Tests/data/elf-rules-old.elf"
  let new : System.FilePath := "Tests/data/elf-rules-new.elf"
  -- format, memory and conditions of the two claims; a part is its name, register, offset, size and access
  let run (tag rules : String) : IO (List (String × String × String)) := do
    IO.FS.writeFile (dir / s!"{tag}.rules.json") rules
    discard <| Builds.answer old new (dir / tag) (fun _ => pure ("unknown", [])) (fun _ => pure ())
      (some (dir / s!"{tag}.rules.json"))
    ["kept", "leaf"].mapM fun name => do
      let path := dir / tag / s!"{name}.json"
      discard <| ClaimFile.loadAny path
      let written ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
      let field (key : String) := (written.getObjVal? key).toOption.elim "none" (·.compress)
      return (field "format", field "memory", field "assume")
  let part (name reg : String) (offset : Int) (bytes : Nat) (access : String) :=
    s!"\{\"access\":\"{access}\",\"at\":\"{reg}\",\"bytes\":{bytes},\"name\":\"{name}\",\"offset\":{offset}}"
  let list (items : List String) := "[" ++ ",".intercalate items ++ "]"
  let frame := part "part1" "sp" (-16) 16 "scratch"
  let sp (n : Nat) := s!"\{\"multipleOf\":{n},\"register\":\"sp\"}"
  let apart (a b : Nat) := s!"\{\"apart\":[\"part{a}\",\"part{b}\"]}"
  let buffer := "{\"name\": \"buffer\", \"at\": \"a0\", \"bytes\": 1, \"access\": \"write\"}"
  let other := "{\"name\": \"other\", \"at\": \"a1\", \"bytes\": 1, \"access\": \"read\"}"
  let kept (assume : List String) : String × String × String :=
    ("2", list [frame, part "part2" "a0" 0 1 "write"], list assume)
  let leaf (assume : List String) : String × String × String :=
    ("2", list [part "part1" "a0" 0 1 "write"], list assume)
  -- `leaf` has no condition of its own, so without one in the rules its claim has none
  let bare : String × String × String := ("2", list [part "part1" "a0" 0 1 "write"], "none")
  let same (label : String) (rules : String) (want : List (String × String × String)) : IO Result := do
    let got ← run label rules
    return check s!"{label}: {repr got}" (got == want)
  let added := s!"\"addMemory\": [{buffer}]"
  let a0 := "{\"register\": \"a0\", \"multipleOf\": 4}"
  let a0Written := "{\"multipleOf\":4,\"register\":\"a0\"}"
  let plain ← ["kept", "leaf"].mapM (Elf.claim old new)
  let untouched ← run "empty" "{\"all\": {\"addMemory\": []}}"
  let written ← ["kept", "leaf"].mapM fun name => IO.FS.readFile (dir / "empty" / s!"{name}.json")
  return .all [
    check s!"an empty list adds nothing: {repr untouched}" (written == plain),
    ← same "parts" s!"\{\"all\": \{{added}}}" [kept [sp 16, apart 1 2], bare],
    ← same "conditions" s!"\{\"all\": \{{added}, \"assume\": [{a0}]}}"
      [kept [a0Written, sp 16, apart 1 2], leaf [a0Written]],
    ← same "no-conditions" s!"\{\"all\": \{{added}, \"assume\": []}}" [kept [sp 16, apart 1 2], leaf []],
    ← same "weaker-sp" s!"\{\"all\": \{{added}, \"assume\": [\{\"register\": \"sp\", \"multipleOf\": 4}]}}"
      [kept [sp 4, sp 16, apart 1 2], leaf [sp 4]],
    ← same "same-sp" s!"\{\"all\": \{{added}, \"assume\": [\{\"register\": \"sp\", \"multipleOf\": 16}]}}"
      [kept [sp 16, apart 1 2], leaf [sp 16]],
    ← same "apart" (s!"\{\"all\": \{\"addMemory\": [{buffer}, {other}], " ++
        "\"assume\": [{\"apart\": [\"other\", \"buffer\"]}]}}") [
      ("2", list [frame, part "part2" "a0" 0 1 "write", part "part3" "a1" 0 1 "read"],
        list [apart 3 2, sp 16, apart 1 2, apart 1 3]),
      ("2", list [part "part1" "a0" 0 1 "write", part "part2" "a1" 0 1 "read"], list [apart 2 1])],
    -- a part of the rules may have the name of the frame's part, and may share bytes with the frame
    ← same "in-frame" ("{\"all\": {\"addMemory\": [{\"name\": \"stack\", \"at\": \"x2\", \"offset\": -16, " ++
        "\"bytes\": 16, \"access\": \"scratch\"}]}}") [
      ("2", list [frame, part "part2" "sp" (-16) 16 "scratch"], list [sp 16]),
      ("2", list [part "part1" "sp" (-16) 16 "scratch"], "none")],
    ← same "replaced" s!"\{\"all\": \{{added}}, \"functions\": \{\"kept\": \{\"addMemory\": [{other}]}}}" [
      ("2", list [frame, part "part2" "a1" 0 1 "read"], list [sp 16, apart 1 2]), bare],
    ← same "removed" s!"\{\"all\": \{{added}}, \"functions\": \{\"kept\": \{\"addMemory\": []}}}" [
      ("2", list [part "stack" "sp" (-16) 16 "scratch"], list [sp 16]), bare],
    -- `memory` takes the place of the frame, and its condition on `sp` stays as without `addMemory`
    ← same "with-memory" s!"\{\"all\": \{{added}}, \"functions\": \{\"kept\": \{\"memory\": [{other}]}}}" [
      ("2", list [part "part1" "a1" 0 1 "read", part "part2" "a0" 0 1 "write"], list [sp 16]), bare]]

def suite : Suite := ⟨"builds", fun _ => do
  let oldBytes ← IO.FS.readBinFile "Tests/data/elf-builds-old.elf"
  let newBytes ← IO.FS.readBinFile "Tests/data/elf-builds-new.elf"
  let tableBytes ← IO.FS.readBinFile "Tests/data/elf-table.elf"
  let dataReloc ← IO.FS.readBinFile "Tests/data/elf-data-reloc.o"
  let object ← IO.FS.readBinFile "Tests/data/elf-left.o"
  let compressed ← IO.FS.readBinFile "Tests/data/elf-compressed.o"
  let reloc ← IO.FS.readBinFile "Tests/data/elf-reloc.o"
  let compare (a b : ByteArray) := do
    let a ← Elf.File.read a
    let b ← Elf.File.read b
    Builds.functions a b
  let expected : List (String × Builds.State) := [
    ("address", .uncovered "the model does not cover instruction 1, 00000517"),
    ("calls", .same),
    ("changed", .changed),
    ("leaves", .same),
    ("only_new", .onlyNew), ("only_old", .onlyOld),
    ("runs_on", .uncovered "the code runs on past its last instruction"),
    ("same", .same), ("twice", .duplicate),
    ("unsized", .unreadable "old: function unsized has no size")]
  let callsOld ← IO.FS.readBinFile "Tests/data/elf-calls-old.elf"
  let callsNew ← IO.FS.readBinFile "Tests/data/elf-calls-new.elf"
  let sameCalls := ["count", "g", "kept", "local", "main", "nine", "nine_arguments", "no_arguments", "nobody_reads",
    "put", "rare", "recursive", "same", "seven", "sum", "through", "twice", "variable"]
  let callStates : List (String × Builds.State) := (sameCalls.map (·, .same)) ++
    (["helped", "no_code", "nowhere", "other_call", "outside_call", "pair", "tail", "uneven"].map
      (·, .changed)) ++
    [("inner", .onlyOld), ("outer", .onlyOld), ("part", .onlyNew), ("rare.cold", .part "rare")]
  let sorted (states : List (String × Builds.State)) := states.mergeSort (·.1 ≤ ·.1)
  -- in a file and itself, the calls to `ext` are the same, but no line is about its code; `nowhere` calls into `g`
  let ownCalls := ((compare callsOld callsOld).toOption.getD []).filter fun (_, state) =>
    state != .same && state != .part "rare"
  -- the last jump of `rare.cold` goes back to `rare`, here to the instruction behind the right one
  let otherPlace := (compare callsOld (callsOld.set! 0x100e 0x40)).toOption.bind (·.lookup "rare")
  -- a call at the end of the code is the end of it only if the function never comes back in both files
  let neverOld ← IO.FS.readBinFile "Tests/data/elf-never-old.elf"
  let neverNew ← IO.FS.readBinFile "Tests/data/elf-never-new.elf"
  let endsWithCall := ["halt", "ping", "pong", "maybe", "ends_maybe", "ends_changes"].map fun name =>
    (name, (compare neverOld neverNew).toOption.bind (·.lookup name))
  let runsOn := Builds.State.uncovered "the code runs on past its last instruction"
  let identical := match compare oldBytes oldBytes with
    | .ok xs => xs.all fun (_, state) => state != .changed && state != .onlyOld && state != .onlyNew
    | .error _ => false
  let stripped := Id.run do
    let mut bytes := oldBytes
    let start := (Elf.number bytes 32 4).toOption.getD 0
    let stride := (Elf.number bytes 46 2).toOption.getD 0
    let count := (Elf.number bytes 48 2).toOption.getD 0
    for i in [0:count] do
      let pos := start + stride * i + 4
      if (Elf.number bytes pos 4).toOption == some 2 then bytes := bytes.set! pos 0
    return bytes
  let relocation := match compare reloc reloc with
    | .ok xs => xs.any fun (name, state) => name == "calls_other" && match state with
      | .unreadable _ => true
      | _ => false
    | .error _ => false
  let tableFile ← IO.ofExcept (Elf.File.read tableBytes |>.mapError IO.userError)
  let some rodata := tableFile.sections.find? (fun sec => (tableFile.sectionName sec).toOption == some ".rodata")
    | throw <| IO.userError "missing rodata"
  let some bss := tableFile.sections.find? (fun sec => (tableFile.sectionName sec).toOption == some ".bss")
    | throw <| IO.userError "missing bss"
  let some symtab := tableFile.sections.find? (·.kind == 2) | throw <| IO.userError "missing symbols"
  let some strings := tableFile.sections[symtab.link]? | throw <| IO.userError "missing strings"
  let mut valuePos := 0
  let mut valueNamePos := 0
  for i in [0:symtab.size / symtab.entry] do
    let p := symtab.offset + i * symtab.entry
    if let .ok offset := Elf.number tableBytes p 4 then
      if (Elf.stringAt tableBytes strings offset).toOption == some "value" then
        valuePos := p
        valueNamePos := strings.offset + offset
  if valuePos == 0 then throw <| IO.userError "missing value"
  let shStart ← IO.ofExcept (Elf.number tableBytes 32 4 |>.mapError IO.userError)
  let shStride ← IO.ofExcept (Elf.number tableBytes 46 2 |>.mapError IO.userError)
  let bssIdx := tableFile.sections.toList.zipIdx.find? (fun (sec, _) => sec.addr == bss.addr && sec.kind == 8)
  let some (_, bssIndex) := bssIdx | throw <| IO.userError "missing bss index"
  let changedTable := tableBytes.set! rodata.offset 3
  let changedSize := tableBytes.set! (valuePos + 8) 5
  let changedName := tableBytes.set! valueNamePos 119
  let changedBss := tableBytes.set! (shStart + shStride * bssIndex + 12) 0xb8
  let changedAs expected bytes := match Builds.compare tableBytes bytes with
    | .ok c => c.code == 2 && c.functions.all (fun (_, state) => state == .same) &&
      c.text.endsWith ("data differs: " ++ expected ++ "\n")
    | .error _ => false
  let tableSame := match Builds.compare tableBytes tableBytes with
    | .ok c => c.code == 0 && c.text.endsWith "data is the same\n"
    | .error _ => false
  let relocatedData := match Builds.compare dataReloc dataReloc with
    | .ok c => c.text.endsWith "data not compared: the linker still changes .data\n" && c.code == 2
    | .error _ => false
  let fullText := "same words but not covered  address: the model does not cover instruction 1, 00000517\n" ++
    "same code                   calls\n" ++
    "changed                     changed\n" ++
    "same code                   leaves\n" ++
    "only in new                 only_new\nonly in old                 only_old\n" ++
    "same words but not covered  runs_on: the code runs on past its last instruction\n" ++
    "same code                   same\nduplicate                   twice\n" ++
    "unreadable                  unsized: old: function unsized has no size\n" ++
    "data differs: .rodata\n" ++
    "there is code outside the functions, and these sections differ: .text\n"
  -- the two bytes at 24 are the low half of the entry address
  let textOf (a b : ByteArray) := match Builds.compare a b with
    | .ok c => some (c.code, c.text)
    | .error _ => none
  let otherEntry := tableBytes.set! 24 ((tableBytes.get! 24) + 4)
  let some text := tableFile.sections.find? (fun sec => (tableFile.sectionName sec).toOption == some ".text")
    | throw <| IO.userError "missing text"
  let mut functionPos := 0
  for i in [0:symtab.size / symtab.entry] do
    let p := symtab.offset + i * symtab.entry
    if (Elf.number tableBytes (p + 12) 1).toOption.map (· % 16) == some 2 then functionPos := p
  -- the function now ends before its last instruction, which then differs
  let shortSymbol := tableBytes.set! (functionPos + 8) 16
  let changedTail := shortSymbol.set! (text.offset + 18) 1
  let writableData := tableBytes.set! (shStart + shStride * bssIndex + 8) 2
  let some functionName := (List.range (tableBytes.size - 9)).find? (fun i =>
      tableBytes.extract i (i + 9) == "add_table".toUTF8)
    | throw <| IO.userError "missing function name"
  let forgedName := tableBytes.set! (functionName + 3) 10
  -- every function symbol of this object gets the size 0, so the linker changes code outside them
  let unsizedReloc := Id.run do
    let number pos len := (Elf.number reloc pos len).toOption.getD 0
    let mut bytes := reloc
    for i in [0:number 48 2] do
      let header := number 32 4 + number 46 2 * i
      if number (header + 4) 4 == 2 then
        for j in [0:number (header + 20) 4 / 16] do
          let symbol := number (header + 16) 4 + 16 * j
          if number (symbol + 12) 1 % 16 == 2 then bytes := bytes.set! (symbol + 8) 0
    return bytes
  let clean : Builds.Comparison := ⟨[("a", .same), ("b", .changed)], .ok [], []⟩
  let nasty := ["", ".", "..", "A", "a", "a-2", "A", "CON", "con.txt", "prn", "aux", "nul",
    "com1", "com9.x", "lpt1", "LPT9.foo", "com0", "lpt10", "x/y", "x\\y", "x:y", "x*y",
    "x?y", "x\"y", "x<y", "x>y", "x|y", "é", "_", "-", ".hidden", "a b", "a\nb"]
  let filenames := Builds.fileNames nasty
  let code := Builds.exitCode clean
  let runs ← claimRuns
  let parts ← parts
  let rules ← rulesRuns
  let withCalls ← rulesWithCalls
  let added ← addedRuns
  return .all [
    runs, parts, rules, withCalls, added,
    check "portable filenames" (Builds.fileNames ["abc-Z_09.txt", ".hidden", "", "a/b", "é"] ==
      ["abc-Z_09.txt.json", "_hidden.json", "_.json", "a_b.json", "_-2.json"]),
    check "filename collisions include generated names" (Builds.fileNames ["a", "A", "a-2", "a"] ==
      ["a.json", "A-2.json", "a-2-2.json", "a-3.json"]),
    check "windows device names" (Builds.fileNames ["CON", "prn.txt", "Aux", "nul", "com1", "COM9.x",
      "lpt1", "LPT9.foo", "com0", "lpt10"] ==
      ["_CON.json", "_prn.txt.json", "_Aux.json", "_nul.json", "_com1.json", "_COM9.x.json",
       "_lpt1.json", "_LPT9.foo.json", "com0.json", "lpt10.json"]),
    check "filename length" (Builds.fileNames [String.ofList (List.replicate 101 'a')] ==
      [String.ofList (List.replicate 100 'a') ++ ".json"]),
    check "nasty filenames are unique ignoring case" (filenames.length == nasty.length &&
      (filenames.map String.toLower).eraseDups.length == nasty.length),
    check "equivalent changed function" (code [("b", .equivalent)] == 0),
    check "missing answer" (code [] == 2),
    check "unknown and no claim" (code [("b", .unknown)] == 2 && code [("b", .noClaim)] == 2),
    check "error and difference precedence" (code [("b", .error)] == 3 &&
      code [("b", .error), ("c", .different)] == 1),
    check "other function states" ([Builds.State.onlyOld, .onlyNew, .duplicate, .uncovered "x",
      .unreadable "x"].all fun state => Builds.exitCode ⟨[("a", state)], .ok [], []⟩ [] == 2),
    check "data and outside affect exit" (Builds.exitCode ⟨[], .ok ["x"], []⟩ [] == 2 &&
      Builds.exitCode ⟨[], .error "x", []⟩ [] == 2 && Builds.exitCode ⟨[], .ok [], ["x"]⟩ [] == 2),
    check "entry address changed" (textOf tableBytes otherEntry ==
      some (2, "same code                   add_table\ndata is the same\nentry address differs\n")),
    check "code past a symbol changed" ((textOf shortSymbol changedTail).any fun (code, out) =>
      code == 2 && out.endsWith
        "data is the same\nthere is code outside the functions, and these sections differ: .text\n"),
    check "a change inside a function is not other code" (textOf tableBytes (tableBytes.set! (text.offset + 18) 1) ==
      some (2, "changed                     add_table\ndata is the same\n")),
    check "code past a symbol only in the new file" ((textOf tableBytes changedTail).any fun (_, out) =>
      out.endsWith "there is code outside the functions, and these sections differ: .text\n"),
    check "linker changes code outside the functions" ((textOf unsizedReloc unsizedReloc).any fun (code, out) =>
      code == 2 && out.endsWith "code outside the functions not compared: the linker still changes .text\n"),
    check "section permissions changed" ((textOf tableBytes writableData).any fun (code, out) =>
      code == 2 && out.endsWith "data differs: .bss\n"),
    check "a name cannot start a line" ((textOf forgedName forgedName).any fun (_, out) =>
      out == "same code                   add?table\ndata is the same\n"),
    check "table against itself" tableSame,
    check "table number changed" (changedAs ".rodata" changedTable),
    check "variable size changed" (changedAs "variables" changedSize),
    check "variable name changed" (changedAs "variables" changedName),
    check "bss address changed" (changedAs ".bss" changedBss),
    check "data relocation" relocatedData,
    check "full comparison text" (match Builds.compare oldBytes newBytes with
      | .ok c => c.text == fullText
      | .error _ => false),
    check "function comparison" ((compare oldBytes newBytes).toOption == some expected),
    check "calls and jumps to the same functions"
      ((compare callsOld callsNew).toOption.map sorted == some (sorted callStates)),
    check s!"calls at the end of the code: {repr endsWithCall}" (endsWithCall == [("halt", some .same),
      ("ping", some .same), ("pong", some .same), ("maybe", some .same), ("ends_maybe", some runsOn),
      ("ends_changes", some runsOn)]),
    check s!"calls to code without a line: {repr ownCalls}" (ownCalls == [
      ("no_code", .uncovered "instruction 4, 6ed030ef, leads out of the function"),
      ("outside_call", .uncovered "instruction 1, 6110306f, leads out of the function")]),
    check s!"a jump to another place in the same function: {repr otherPlace}" (otherPlace == some .changed),
    check "identical files have no changed or missing functions" identical,
    check "stripped program is rejected" (match compare stripped stripped with
      | .error e => e == "no function symbols; the program may be stripped"
      | .ok _ => false),
    check "compressed and uncompressed code differs"
      ((compare object compressed).toOption == some [("example", .changed)]),
    check "unresolved relocation is unreadable" relocation]⟩
end Tests.Builds
