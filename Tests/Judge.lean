/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Different
import Matchmark.Trusted.Judge
import Tests.Samples

/-! Tries to get bad proofs past the judge. Only the two good ones may be accepted. -/

namespace Tests.Judge

open Lean (Json)
open Matchmark Matchmark.Prove Samples
open System (FilePath)

-- Preserve the exact RISC-V challenge text as other processors are added.
#guard Challenge.source ⟨[0x00000013#32], [0x00000013#32], [.eq 1#5 2#32], [3#5], [], []⟩ .equivalent ==
  "import Matchmark.Trusted.Claim\n\nopen Matchmark Matchmark.RV32\n\ndef claim : Claim where\n  left := [0x00000013#32]\n  right := [0x00000013#32]\n  assume := [.eq 1#5 0x00000002#32]\n  mayDiffer := [3#5]\n\ntheorem verdict : claim.Equivalent := by\n  sorry\n"

/--
Forged versions of an exported proof, with the start of the judge's answer. Lean itself would never
write them. In an export every name and every term has a number.
-/
def forgeries (exported : String) : Except String (List (String × String × String)) := do
  let lines := (exported.splitOn "\n").filter (· ≠ "")
  let find (what : String) (good : String → Bool) : Except String String :=
    ((lines.find? good).elim (.error s!"the export has no {what}")) .ok
  let nameOf (s : String) : Except String Nat := do
    let line ← find s (·.endsWith s!"\"str\":\{\"pre\":0,\"str\":\"{s}\"}}")
    (← Json.parse line).getObjValAs? Nat "in"
  let verdict ← nameOf "verdict"
  let propext ← nameOf "propext"
  let proved ← find "theorem" (·.startsWith s!"\{\"thm\":\{\"all\":[{verdict}],")
  let granted ← find "axiom" fun line =>
    line.startsWith "{\"axiom\":" && line.contains s!"\"name\":{propext},"
  let statement ← (← (← Json.parse proved).getObjVal? "thm").getObjValAs? Nat "type"
  let lastTerm ← (← Json.parse (← find "term" fun line =>
    line.contains "\"ie\":" && (lines.reverse.find? (·.contains "\"ie\":")) == some line)).getObjValAs? Nat "ie"
  let theoremLine (proof : Nat) := s!"\{\"thm\":\{\"all\":[{verdict}],\"levelParams\":[]," ++
    s!"\"name\":{verdict},\"type\":{statement},\"value\":{proof}}}"
  let axiomLine (name : Nat) :=
    s!"\{\"axiom\":\{\"isUnsafe\":false,\"levelParams\":[],\"name\":{name},\"type\":{statement}}}"
  let version (without more : List String) :=
    "\n".intercalate (lines.filter (!without.contains ·) ++ more) ++ "\n"
  return [
    ("the statement as its own proof", version [proved] [theoremLine statement],
      "these proof checkers refuse it: "),
    ("the statement as an axiom", version [proved] [axiomLine verdict],
      "it does not prove this claim: "),
    ("`propext` restated as the statement", version [proved, granted] [axiomLine propext,
      s!"\{\"const\":\{\"name\":{propext},\"us\":[]},\"ie\":{lastTerm + 1}}", theoremLine (lastTerm + 1)],
      "it does not prove this claim: "),
    ("only the first half", (exported.take (exported.length / 2)).toString,
      "it does not prove this claim: ")]

def armClaim : Armv6M.Claim := {
  left := [0x4008#16, 0x4770#16]
  right := [0x4008#16, 0x4008#16, 0x4770#16]
  assume := [.bit ⟨14, by decide⟩ ⟨0, by decide⟩ true]
  mayDiffer := []
  compareFlags := false }

def armProof : String := "  constructor\n  · refine ⟨⟨fun _ => 1#32, ⟨false, false, false, false⟩⟩, ?_⟩\n    simp [claim, Claim.Allows, Cond.Holds]\n  · intro s hs\n    have hlr : (s.regs ⟨14, by decide⟩).getLsbD 0 = true := by\n      simpa [claim, Claim.Allows, Cond.Holds] using hs\n    let t := exec s (.ands 0#3 1#3)\n    let u := exec t (.ands 0#3 1#3)\n    let a : Exit := ⟨s.regs ⟨14, by decide⟩ &&& 0xfffffffe#32, t⟩\n    let b : Exit := ⟨s.regs ⟨14, by decide⟩ &&& 0xfffffffe#32, u⟩\n    refine ⟨a, b, ?_, ?_, ?_⟩\n    · apply Returns.step (index' := 1) (s' := t)\n      · rfl\n      · apply Returns.ret\n        simp [step, claim, decode, t, exec, write, low, hlr, a]\n        exact hlr\n    · apply Returns.step (index' := 1) (s' := t)\n      · rfl\n      · apply Returns.step (index' := 2) (s' := u)\n        · rfl\n        · apply Returns.ret\n          simp [step, claim, decode, u, t, exec, write, low, hlr, b]\n          exact hlr\n    · simp only [Claim.Agree, a, b, claim, Bool.false_eq_true, false_implies, and_true, true_and]\n      intro i hi\n      simp only [t, u, exec, write, low]\n      split <;> simp_all\n      simp [BitVec.and_assoc]\n"

def armDifference : Armv6M.Claim := {
  left := [0x2000#16, 0x4770#16], right := [0x2001#16, 0x4770#16]
  assume := [], mayDiffer := [], compareFlags := false }

def armDifferentProof : String := "  let s : State := ⟨fun _ => 1#32, ⟨false, false, false, false⟩⟩\n  let a : Exit := ⟨0#32, exec s (.movs 0#3 0#8)⟩\n  let b : Exit := ⟨0#32, exec s (.movs 0#3 1#8)⟩\n  refine ⟨s, a, b, ?_, ?_, ?_, ?_⟩\n  · simp [Claim.Allows, claim]\n  · apply Returns.step (index' := 1) (s' := exec s (.movs 0#3 0#8))\n    · rfl\n    · apply Returns.ret\n      simp [step, claim, decode, s, exec, write, low, a, b]\n  · apply Returns.step (index' := 1) (s' := exec s (.movs 0#3 1#8))\n    · rfl\n    · apply Returns.ret\n      simp [step, claim, decode, s, exec, write, low, a, b]\n  · simp [Claim.Agree, claim, a, b, exec, write, low, s]\n"

/-- Export a handwritten proof in the same isolated project used by the judge. -/
def exportArm (dir : FilePath) (c : Armv6M.Claim) (v : Verdict) (proof : String) : IO FilePath := do
  Project.write dir
  Project.writeFile dir "Solution.lean" ("import Std.Tactic.BVDecide\n" ++
    Challenge.armHeader c ++ Challenge.statement v ++ proof)
  let run (args : Array String) := do
    let some out ← Project.run dir "lake" args 180
      | throw <| IO.userError "Arm proof command timed out"
    if out.code != 0 then throw <| IO.userError (out.out ++ out.err)
    return out.out
  discard <| run #["build", "Matchmark"]
  discard <| run #["env", "lean", "-o", ".lake/build/lib/lean/Solution.olean", "Solution.lean"]
  let exported ← run (#["env", "leanexport", "Solution", "--", "verdict"] ++ alwaysExported)
  let file := dir / "proof.export"
  IO.FS.writeFile file exported
  return file

def armFixture : Armv6M.Claim := {
  left := [0#16, 0xffff#16], right := [0x4770#16]
  assume := [.eq ⟨0, by decide⟩ 0#32, .below ⟨14, by decide⟩ 0xffffffff#32,
    .bit ⟨0, by decide⟩ ⟨0, by decide⟩ false,
    .bit ⟨14, by decide⟩ ⟨31, by decide⟩ true,
    .flag .n true, .flag .n false, .flag .z true, .flag .z false,
    .flag .c true, .flag .c false, .flag .v true, .flag .v false]
  mayDiffer := [⟨0, by decide⟩, ⟨14, by decide⟩], compareFlags := true }

/-- A report of the judge with these results for some of its steps. -/
def report (changed : List (String × String) := []) (answer := "accepted")
    (checkers : List (String × String) := [("Lean default", "success"), ("Lean paranoid", "success"),
      ("con-leche", "success"), ("con-ron", "success"), ("lean4lean", "success"),
      ("nanoda", "success")]) :
    String :=
  let step (result : String) : Json := .mkObj [("judgement", .str result),
    ("output", .mkObj [("str", .mkObj [("string", .str "the message")])])]
  let steps := ["resolve_dependencies", "build_challenge", "export_challenge",
    "compare_statements", "check_axioms"].map fun name =>
      (name, step ((changed.lookup name).getD "success"))
  let checkers := checkers.map fun (name, result) => (name, step result)
  (Json.mkObj [("judgement", .str answer),
    ("report", .mkObj (("kernel_reports", .mkObj checkers) :: steps))]).compress

/-- Which kind of answer this is, and its text. -/
def describe : Except String Judge.Outcome → String
  | .ok (.accepted checkers) => s!"accepted: {checkers}"
  | .ok (.rejected reason) => s!"rejected: {reason}"
  | .ok (.notJudged reason) => s!"not judged: {reason}"
  | .error e => s!"unreadable: {e}"

/-- Made-up reports, the exit code, and the start of what has to be read from them. -/
def reports : List (String × UInt32 × String) := [
  (report, 0, "accepted: [Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda]"),
  (report, 1, "unreadable: exit code 1"),
  (report (answer := "failure"), 0, "unreadable: exit code 0"),
  (report (checkers := []), 0, "unreadable: Lean's own kernel is not in it"),
  (report (checkers := [("other", "success")]), 0, "unreadable: Lean's own kernel is not in it"),
  (report (checkers := [("Lean default", "success")]), 0, "unreadable: a required proof checker is missing"),
  (report (checkers := [("Lean default", "skipped")]), 0, "unreadable: a step was left out"),
  (report (checkers := [("Lean default", "success"), ("other", "failure")]), 1,
    "rejected: these proof checkers refuse it: other"),
  (report [("compare_statements", "failure")], 1,
    "rejected: it does not prove this claim: the message"),
  (report [("compare_statements", "skipped")], 0, "unreadable: a step was left out"),
  (report [("check_axioms", "failure")], 1,
    "rejected: it takes too much for granted: the message"),
  (report [("check_axioms", "skipped")], 0, "unreadable: a step was left out"),
  (report [("build_challenge", "failure"), ("compare_statements", "skipped")], 1,
    "not judged: the judge failed at the step build_challenge: the message"),
  ("", 2, "unreadable: "),
  ("{}", 0, "unreadable: "),
  ("{\"judgement\": \"accepted\"}", 0, "unreadable: ")]

/-- `sw a1, 1024(x0)` against nothing. They do the same if what these four bytes hold does not count. -/
def memoryClaim : Claim := ⟨[0x40b02023#32, 0x00008067#32], [0x00008067#32], [], [],
  [⟨0#5, 1024#32, 4, .scratch⟩], []⟩

def memoryProof : Draft where
  verdict := .equivalent
  proof :=
"  refine ⟨⟨⟨fun _ => 0#32, fun _ => 0#8⟩, by simp [claim, Claim.Allows]⟩, ?_⟩
  intro ⟨r, mem⟩ _
  let mem' := writeMem mem 1024#32 (read r 11#5) 4
  refine ⟨⟨read r 1#5 &&& 0xfffffffe#32, r, mem'⟩,
    ⟨read r 1#5 &&& 0xfffffffe#32, r, mem⟩, ?_, ?_, ?_⟩
  · apply Returns.step (index' := 1) (s' := ⟨r, mem'⟩)
    · simp [step, claim, Claim.parts, Part.region, allowed, Region.Has,
        Encoded.decode, decode, RV32.read, Store.size, mem']
    · exact .ret rfl
  · exact .ret rfl
  · refine ⟨rfl, (fun _ _ => rfl), ?_⟩
    intro address outside
    have no (a : Word) (h : a = 1024#32 ∨ a = 1025#32 ∨ a = 1026#32 ∨ a = 1027#32) : address ≠ a := by
      intro eq
      apply outside
      subst address
      rcases h with rfl | rfl | rfl | rfl <;>
        simp [Claim.mayDifferAt, claim, Part.region, Region.Has, RV32.read]
    simp [mem', writeMem, no 1024#32 (by simp), no 1025#32 (by simp),
      no 1026#32 (by simp), no 1027#32 (by simp)]"

/-- The same code is different if the bytes count: here `a1` is one, and all of memory is zero. -/
def memoryDifferentProof : Draft where
  verdict := .different
  proof :=
"  let r : Regs := fun i => if i = 11#5 then 1#32 else 0#32
  let m : Mem := fun _ => 0#8
  let m' := writeMem m 1024#32 (read r 11#5) 4
  refine ⟨⟨r, m⟩, ⟨0#32, r, m'⟩, ⟨0#32, r, m⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Claim.Allows, claim]
  · apply Returns.step (index' := 1) (s' := ⟨r, m'⟩)
    · simp [step, claim, Claim.parts, Part.region, allowed, Region.Has,
        Encoded.decode, decode, RV32.read, Store.size, m', r]
    · apply Returns.ret
      simp [step, claim, Encoded.decode, decode, RV32.read, r]
  · apply Returns.ret
    simp [step, claim, Encoded.decode, decode, RV32.read, r]
  · simp [Exit.Aligned]
  · simp [Exit.Aligned]
  · intro h
    have same := h.2.2 1024#32 (by simp [Claim.mayDifferAt, claim, Part.region, Region.Has, RV32.read])
    simp [m', m, r, writeMem, RV32.read] at same"

/-- `sw a1, 1024(x0); sw a1, 1028(x0)` against the same stores in the other order. -/
def orderClaim : Claim := ⟨[0x40b02023#32, 0x40b02223#32, 0x00008067#32],
  [0x40b02223#32, 0x40b02023#32, 0x00008067#32], [], [], [⟨0#5, 1024#32, 8, .write⟩], []⟩
def orderProof : Draft where
  verdict := .equivalent
  proof :=
"  refine ⟨⟨⟨fun _ => 0#32, fun _ => 0#8⟩, by simp [claim, Claim.Allows]⟩, ?_⟩
  intro ⟨r, m⟩ _
  let v := read r 11#5
  let a := writeMem m 1024#32 v 4
  let b := writeMem m 1028#32 v 4
  let ab := writeMem a 1028#32 v 4
  let ba := writeMem b 1024#32 v 4
  have same : ab = ba := by
    funext i
    simp only [ab, ba, a, b, writeMem]
    by_cases h0 : i = 1024#32 <;> by_cases h1 : i = 1025#32 <;>
      by_cases h2 : i = 1026#32 <;> by_cases h3 : i = 1027#32 <;>
      by_cases h4 : i = 1028#32 <;> by_cases h5 : i = 1029#32 <;>
      by_cases h6 : i = 1030#32 <;> by_cases h7 : i = 1031#32 <;> simp_all
  refine ⟨⟨read r 1#5 &&& 0xfffffffe#32, r, ab⟩,
    ⟨read r 1#5 &&& 0xfffffffe#32, r, ba⟩, ?_, ?_, ?_⟩
  · apply Returns.step (index' := 1) (s' := ⟨r, a⟩)
    · simp [step, claim, Claim.parts, Part.region, allowed, Region.Has,
        Encoded.decode, decode, RV32.read, Store.size, a, v]
    · apply Returns.step (index' := 2) (s' := ⟨r, ab⟩)
      · simp [step, claim, Claim.parts, Part.region, allowed, Region.Has,
          Encoded.decode, decode, RV32.read, Store.size, ab, a, v]
      · exact .ret rfl
  · apply Returns.step (index' := 1) (s' := ⟨r, b⟩)
    · simp [step, claim, Claim.parts, Part.region, allowed, Region.Has,
        Encoded.decode, decode, RV32.read, Store.size, b, v]
    · apply Returns.step (index' := 2) (s' := ⟨r, ba⟩)
      · simp [step, claim, Claim.parts, Part.region, allowed, Region.Has,
          Encoded.decode, decode, RV32.read, Store.size, ba, b, v]
      · exact .ret rfl
  · refine ⟨rfl, (fun _ _ => rfl), ?_⟩
    intro i _
    exact congrFun same i"

def suite : Suite where
  name := "judge"
  run _ := IO.FS.withTempDir fun dir => do
    -- every proof gets its own folder, because an export always has the same name in it
    let export' (name : String) (d : Draft) (modules : Option FilePath := none) :=
      IO.asTask <| proofOf do
        (← Workshop.setUp (dir / name) swapped modules).try d 120
    let good ← export' "good" swappedProof
    let withSorry ← export' "sorry" { swappedProof with proof := "  sorry" }
    let withAxiom ← export' "axiom" { swappedProof with
      lemmas := "axiom invented : claim.Equivalent\n", proof := "  exact invented" }
    let otherModel ← export' "model" swappedProof <| ← Library.compile (dir / "changed") <|
      Project.files.map fun (path, content) =>
        (path, content.replace "if i = 0#5 then 0#32 else r i" "if i = 0#5 then 1#32 else r i")
    let difference ← IO.asTask <| proofOf do
      Different.prove (← Workshop.setUp (dir / "different") orAdd) orAddInput 120
    let good ← IO.ofExcept good.get
    let difference ← IO.ofExcept difference.get
    let memoryGood ← proofOf do
      (← Workshop.setUp (dir / "memory") memoryClaim).try memoryProof 120
    let memoryWrite := { memoryClaim with memory := [⟨0#5, 1024#32, 4, .write⟩] }
    let memoryDifferent ← proofOf do
      (← Workshop.setUp (dir / "memory-different") memoryWrite).try memoryDifferentProof 120
    let orderGood ← proofOf do
      (← Workshop.setUp (dir / "memory-order") orderClaim).try orderProof 120
    let first : Part := ⟨0#5, 1024#32, 4, .write⟩
    let second : Part := ⟨0#5, 1028#32, 4, .write⟩
    let conditional := { orderClaim with assume := [.multipleOf 10#5 4, .apart first second] }
    let proofText := orderProof.proof.replace "by simp [claim, Claim.Allows]"
      "by simp [claim, Claim.Allows, Cond.Holds, Part.region, Region.Has, RV32.read]; intro address; bv_omega"
    let conditionalProof := { orderProof with proof := proofText, imports := ["Matchmark.Prove.Memory"] }
    let conditionalGood ← proofOf do
      (← Workshop.setUp (dir / "memory-conditions") conditional).try conditionalProof 120
    let armGood ← exportArm (dir / "arm") armClaim .equivalent armProof
    let armDifferent ← exportArm (dir / "arm-different") armDifference .different armDifferentProof
    -- Compile the emitted Lean and compare it with the independently derived representation.
    for c in [armFixture, { armFixture with compareFlags := false }] do
      Project.writeFile (dir / "arm") "RoundTrip.lean" (Challenge.armHeader c ++
        "example : claim = (" ++ (reprStr c).replace "\n" " " ++ " : Claim) := by decide\n")
      let some out ← Project.run (dir / "arm") "lake" #["env", "lean", "RoundTrip.lean"] 180
        | throw <| IO.userError "Arm claim round trip timed out"
      if out.code != 0 then throw <| IO.userError (out.out ++ out.err)
    let judge (label : String) (c : Claim) (v : Verdict) (file : FilePath) (expected : String) :
        IO Result := do
      let answer := describe (.ok (← Judge.judge c v file))
      return check s!"{label}: {answer}" (answer.startsWith expected)
    let write (name text : String) : IO FilePath := do
      IO.FS.writeFile (dir / name) text
      return dir / name
    let forged ← (← IO.ofExcept (forgeries (← IO.FS.readFile good))).mapM
      fun (label, text, expected) => do
        let file ← write s!"{label}.export" text
        return judge label swapped .equivalent file s!"rejected: {expected}"
    let other := "rejected: it does not prove this claim: "
    let axioms := "rejected: it takes too much for granted: "
    let judgeArm (label : String) (c : Armv6M.Claim) (file : FilePath) (expected : String) : IO Result := do
      let answer := describe (.ok (← Judge.judgeFor (.armv6m c) .equivalent file))
      return check s!"{label}: {answer}" (answer.startsWith expected)
    let judgeArmDifference (c : Armv6M.Claim) (expected : String) : IO Result := do
      let answer := describe (.ok (← Judge.judgeFor (.armv6m c) .different armDifferent))
      return check s!"Arm different: {answer}" (answer.startsWith expected)
    let judged ← sideBySide <| forged ++ [
      judge "memory conditions" conditional .equivalent conditionalGood "accepted: [Lean default, ",
      judge "memory proof without apart" { conditional with assume := [.multipleOf 10#5 4] } .equivalent conditionalGood other,
      judge "memory proof without multipleOf" { conditional with assume := [.apart first second] } .equivalent conditionalGood other,
      judge "stores in either order" orderClaim .equivalent orderGood "accepted: [Lean default, ",
      judge "scratch memory proof" memoryClaim .equivalent memoryGood "accepted: [Lean default, ",
      judge "memory-only difference" memoryWrite .different memoryDifferent "accepted: [Lean default, ",
      judge "scratch proof with write" memoryWrite .equivalent memoryGood other,
      judge "scratch proof without a part" { memoryClaim with memory := [] } .equivalent memoryGood other,
      judge "scratch proof with another register" { memoryClaim with memory := [⟨2#5, 1024#32, 4, .scratch⟩] } .equivalent memoryGood other,
      judge "scratch proof with another offset" { memoryClaim with memory := [⟨0#5, 1028#32, 4, .scratch⟩] } .equivalent memoryGood other,
      judge "scratch proof with another size" { memoryClaim with memory := [⟨0#5, 1024#32, 8, .scratch⟩] } .equivalent memoryGood other,
      judgeArmDifference armDifference "accepted: [Lean default, ",
      judgeArmDifference { armDifference with mayDiffer := [⟨0, by decide⟩] } other,
      judgeArm "Arm proof" armClaim armGood "accepted: [Lean default, ",
      judgeArm "Arm proof without return condition" { armClaim with assume := [] } armGood other,
      judgeArm "Arm proof with flags" { armClaim with compareFlags := true } armGood other,
      judgeArm "Arm proof with another excluded register" { armClaim with mayDiffer := [⟨2, by decide⟩] } armGood other,
      judgeArm "RISC-V proof for Arm" armClaim good other,
      judge "Arm proof for RISC-V" swapped .equivalent armGood other,
      judge "a good proof" swapped .equivalent good "accepted: [Lean default, ",
      judge "a good proof of a difference" orAdd .different difference "accepted: [Lean default, ",
      judge "a proof for another claim" { swapped with mayDiffer := [10#5] } .equivalent good other,
      judge "a proof for the other verdict" orAdd .equivalent difference other,
      judge "a proof with `sorry`" swapped .equivalent (← IO.ofExcept withSorry.get) axioms,
      judge "a proof with its own axiom" swapped .equivalent (← IO.ofExcept withAxiom.get) axioms,
      judge "a proof for another model" swapped .equivalent (← IO.ofExcept otherModel.get) other,
      judge "an empty file" swapped .equivalent (← write "empty" "") other,
      judge "a file with other text" swapped .equivalent (← write "text" "good proof") other]
    return .all <| judged :: reports.map fun (text, exitCode, expected) =>
      let answer := describe (Judge.read exitCode text)
      check s!"'{answer}' is read from {text}, not '{expected}'" (answer.startsWith expected)

end Tests.Judge
