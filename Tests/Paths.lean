/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Check
import Tests.Place

/-!
Code with branches, followed along all its ways, on made-up inputs.

That there are right numbers for the rows of `Paths.follow` is a theorem. Here they are worked out from the clauses,
which leave one number for each row, and the model says what has to come out.
-/

set_option autoImplicit false

namespace Tests.Paths

open Matchmark Matchmark.Prove Matchmark.Prove.Sat RV32 Place

/-- A number without a size stands for a 32-bit instruction. -/
private instance (n : Nat) : OfNat Encoded n := ⟨.word (.ofNat 32 n)⟩

/-- Made-up registers. Often one of them is a number at which something changes, or two are the same. -/
private def input (seed : Nat) : Array Word := Id.run do
  let special : Array Nat := #[0, 1, 2, 0x7fffffff, 0x80000000, 0xffffffff]
  let mut g := mkStdGen seed
  let mut r := #[0#32]
  for _ in [1:32] do
    let (kind, g1) := randNat g 0 11
    let (any, g2) := randNat g1 0 0xffffffff
    g := g2
    r := r.push (.ofNat 32 (special.getD kind any))
  return if seed % 3 == 0 then r.set! 11 (r.getD 10 0#32) else r

private def begun (code : List Encoded) : Option Paths := Paths.start code (Sat.start 32 []) .empty

/-- Code that uses no memory has no cells. -/
private def noCells : Layout := { width := 32, slots := .empty }

/-- Follows code from its start, for at most `limit` steps. -/
private def followed (code : List Encoded) (limit : Nat := 100) (order : Option Order := none) : Option Paths :=
  (begun code).bind (·.follow code (lines code) noCells order limit)

/-- Follows code by a plan, as a proof does. -/
private def planned (code : List Word) (plan : List Nat) : Option Paths :=
  (begun code).bind (·.along code (lines code) noCells none plan)

/--
What is wrong with the code followed for some steps, with the registers `r` at the start. The clauses have to
leave one number for each row, and exactly one guard has to be true. From that place on the model has to end like
from the start, unless the place was given up. If the model does not return, no run may be at the end.
-/
private def wrong (code : List Encoded) (after : Paths) (r : Array Word) : Option String :=
  match numbers after r (after.places.flatMap fun p => (List.range 32).map p.row) with
  | .error e => some e
  | .ok all =>
  let rows (q : Nat) : Word := all.getD q 0#32
  let regs (row : Nat → Nat) : Regs := fun i => rows (row i.toNat)
  let same (a b : Regs) : Bool := (List.range 32).all fun i => read a (.ofNat 5 i) == read b (.ofNat 5 i)
  match after.places.filter (·.guard.eval rows), runFor code [] 1000 0 ⟨regs id, fun _ => 0#8⟩ with
    | [p], some e =>
      if code.length < p.index then none else
      let last := if p.index = code.length then some (regs p.row)
        else (runFor code [] 1000 p.index ⟨regs p.row, fun _ => 0#8⟩).map (·.regs)
      if last.any (same · e.regs) then none else some "the place holds wrong registers"
    | [p], none =>
      if code.length < p.index then none else
      if p.index < code.length && (runFor code [] 1000 p.index ⟨regs p.row, fun _ => 0#8⟩).isNone then none
      else some "the model does not return"
    | here, _ => some s!"{here.length} guards are one"

/-- Follows code to its end, for `count` inputs. -/
private def toTheEnd (name : String) (code : List Encoded) (count : Nat) : Result :=
  match followed code with
  | none => check s!"{name}: gives up" false
  | some after => Result.all <|
    check s!"{name}: one place at the end" (after.places.map (·.index) == [code.length]) ::
    (List.range count).map fun seed =>
      let found := wrong code after (input seed)
      check s!"{name}, input {seed}: {found.getD ""}" found.isNone

/-- Follows code to its end, for `count` inputs. Those that leave the code have to be at the place behind the end. -/
private def leaves (name : String) (code : List Encoded) (count : Nat) : Result :=
  match followed code with
  | none => check s!"{name}: gives up" false
  | some after => Result.all <|
    check s!"{name}: not one place at the end and one behind it"
      (after.places.map (·.index) == [code.length, code.length + 1]) ::
    (List.range count).map fun seed =>
      let r := input seed
      let all := (numbers after r []).toOption.getD #[]
      let out := after.places.any fun p => p.index == code.length + 1 && p.guard.eval (all.getD · 0#32)
      let stuck := (runFor code [] 1000 0 ⟨fun i => r.getD i.toNat 0#32, fun _ => 0#8⟩).isNone
      let found := wrong code after r <|> if out == stuck then none else some s!"out of the code: {out}"
      check s!"{name}, input {seed}: {found.getD ""}" found.isNone

/-- Stops on the way, after every number of steps up to `limit`. -/
private def onTheWay (name : String) (code : List Encoded) (limit count : Nat) : Result :=
  Result.all <| (List.range (limit + 1)).flatMap fun steps =>
    match followed code steps with
    | none => [check s!"{name}: gives up in {steps} steps" false]
    | some after => (List.range count).map fun seed =>
      let found := wrong code after (input seed)
      check s!"{name}, {steps} steps, input {seed}: {found.getD ""}" found.isNone

/--
A made-up order. Some instructions have their turn at the same time, and in up to three parts of the code places with
different numbers in one of the registers `a0` to `a3` stay apart. One place becomes two at about half of the
instructions whose result is 0 or 1.
-/
private def madeUp (code : List Encoded) (seed : Nat) : Plan := Id.run do
  let mut g := mkStdGen seed
  let mut turns := []
  for _ in code do
    let (number, g1) := randNat g 0 (2 * code.length)
    g := g1
    turns := number :: turns
  let mut apart := []
  for _ in [0:seed % 4] do
    let (first, g1) := randNat g 0 code.length
    let (more, g2) := randNat g1 0 (2 * code.length)
    let (reg, g3) := randNat g2 10 13
    let (down, g4) := randNat g3 0 1
    g := g4
    apart := ⟨first, first + more, reg, down == 1⟩ :: apart
  let mut split := []
  for index in [0:code.length] do
    let (yes, g1) := randNat g 0 1
    g := g1
    if yes == 1 then split := index :: split
  return { steps := [], turns, apart, split }

/-- Follows code in made-up orders, and stops on the way after every number of steps up to `limit`. -/
private def anyOrder (name : String) (code : List Encoded) (limit orders count : Nat) : Result :=
  Result.all <| (List.range orders).flatMap fun order =>
    let plan := madeUp code order
    (List.range (limit + 1)).flatMap fun steps =>
      match followed code steps plan.order with
      | none => [check s!"{name}, {repr plan}: gives up in {steps} steps" false]
      | some after => (List.range count).map fun seed =>
        let found := wrong code after (input seed)
        check s!"{name}, {repr plan}, {steps} steps, input {seed}: {found.getD ""}" found.isNone

/-- After `code`, this other code needs no new clauses, and it gets to the same rows with the same guards. -/
private def shares (name : String) (code other : List Encoded) (limit : Nat := 100) : Result :=
  let places (s : Paths) := s.places.map fun p => (p.guard, (List.range 32).map p.row)
  let found := do
    let a ← followed code limit
    let b ← (← Paths.start other (a.state (Sat.start 32 []).row) a.facts).follow other (lines other) noCells none
      limit
    return (b.families.length - a.families.length, places a == places b)
  check s!"{name}: new clauses, and whether the places are the same: {found}" (found == some (0, true))

/-- Without a branch there have to be the same rows and clauses as from one instruction after the other. -/
private def straight (name : String) (code : List Encoded) : Result :=
  let lits (ls : List Lit) := ls.map fun l => (l.row, l.bit, l.value)
  let families (fs : List Family) := fs.map fun f => (f.count, lits f.fixed, lits f.moving)
  let known (ks : List Sat.Known) := ks.map fun k => (k.row, k.zeros, k.ones)
  let expected := do (← instructions code).foldlM Sat.step (Sat.start 32 [])
  check s!"{name}: not the same as without places" <| match expected, followed code with
    | some a, some b => families a.families == families b.families && known a.known == known b.known &&
      a.next == b.next && b.places.map (fun p => (List.range 32).map p.row) == [(List.range 32).map a.row]
    | _, _ => false

/-- Every run leaves the code, so only the place behind the end is left. -/
private def allLeave (name : String) (code : List Encoded) : Result :=
  let found := (followed code).map (·.places.map (·.index))
  check s!"{name}: {found}" (found == some [code.length + 1])

private def givesUp (name : String) (code : List Encoded) : Result :=
  check s!"{name}: does not give up" (followed code).isNone

/-- `bgez a0, 1f; neg a0, a0; 1: ret` -/
private def absolute : List Word := [0x00055463, 0x40a00533, 0x00008067]

/-- `bne a0, a1, 1f; add a0, a0, a2; xori a0, a0, 5; j 2f; 1: sub a0, a1, a2; xori a0, a0, 5;`
`2: addi a0, a0, 7; ret` -/
private def choose : List Word :=
  [0x00b51863, 0x00c50533, 0x00554513, 0x00c0006f, 0x40c58533, 0x00554513, 0x00750513, 0x00008067]

/-- `bltu a0, a1, 1f; mv a0, a1; ret; 1: slli a0, a0, 3; ret` -/
private def twoReturns : List Word := [0x00b56663, 0x00058513, 0x00008067, 0x00351513, 0x00008067]

/-- `beqz a0, 3f; blt a0, a1, 1f; sub a0, a0, a1; j 2f; 1: add a0, a0, a1; 2: xori a0, a0, 1;`
`3: addi a0, a0, 2; ret` -/
private def nested : List Word :=
  [0x00050c63, 0x00b54663, 0x40b50533, 0x0080006f, 0x00b50533, 0x00154513, 0x00250513, 0x00008067]

/-- `choose` with `beq`, and the two parts in the other order -/
private def chooseTurned : List Word :=
  [0x00b50863, 0x40c58533, 0x00554513, 0x00c0006f, 0x00c50533, 0x00554513, 0x00750513, 0x00008067]

/-- `twoReturns` with `j 2f` for the first `ret`, and `2: ret` at the end -/
private def oneReturn : List Word := [0x00b56663, 0x00058513, 0x0080006f, 0x00351513, 0x00008067]

/-- `nested` with `bge`, and the two parts of the inner `if` in the other order -/
private def nestedTurned : List Word :=
  [0x00050c63, 0x00b55663, 0x00b50533, 0x0080006f, 0x40b50533, 0x00154513, 0x00250513, 0x00008067]

/-- `1: add a2, a2, a0; addi a1, a1, -1; bnez a1, 1b; mv a0, a2; ret` -/
private def rounds : List Word := [0x00a60633, 0xfff58593, 0xfe059ce3, 0x00060513, 0x00008067]

/-- `andi a1, a1, 3; addi a1, a1, 1; li a2, 0`, and then one to four rounds -/
private def loop : List Word := [0x0035f593, 0x00158593, 0x00000613] ++ rounds

/--
Gives up `loop` after some of its rounds. There are three steps before it and three in each round. Exactly the
inputs that need no more rounds have to be at the end.
-/
private def givenUp (count : Nat) : Result :=
  let name := s!"loop, given up after {count} rounds"
  match planned loop [3 + 3 * count, 100] with
  | none => check s!"{name}: gives up everything" false
  | some after => Result.all <|
    check s!"{name}: not one place at the end and one behind it"
      (after.places.map (·.index) == [loop.length, loop.length + 1]) ::
    (List.range 50).map fun seed =>
      let r := input seed
      let all := (numbers after r []).toOption.getD #[]
      let ended := after.places.any fun p => p.index == loop.length && p.guard.eval (all.getD · 0#32)
      let enough := (r.getD 11 0#32 &&& 3#32).toNat < count
      let found := wrong loop after r <|> if ended == enough then none else some s!"at the end: {ended}"
      check s!"{name}, input {seed}: {found.getD ""}" found.isNone

/--
Gives up the first place after every number of steps up to `limit`, and follows the others to the end. If it was
the only one, nothing is left to go on with.
-/
private def oneGivenUp (name : String) (code : List Word) (limit count : Nat) : Result :=
  Result.all <| (List.range (limit + 1)).flatMap fun steps =>
    match planned code [steps, 100] with
    | none =>
      let only := (followed code steps).any fun s => s.places.length = 1 && s.places.all (·.index < code.length)
      [check s!"{name}: gives up everything after {steps} steps" only]
    | some after => (List.range count).map fun seed =>
      let found := wrong code after (input seed)
      check s!"{name}, one place given up after {steps} steps, input {seed}: {found.getD ""}" found.isNone

/-- `beq a0, a1, .+400; addi a0, a0, 1; bltu a0, a2, .-400; xor a0, a0, a2; ret` -/
private def twoWaysOut : List Word := [0x18b50863, 0x00150513, 0xe6c568e3, 0x00c54533, 0x00008067]

/-- `andi a1, a1, 3; 1: beq a0, a1, .+400; addi a0, a0, 1; addi a1, a1, -1; bgez a1, 1b; ret` -/
private def outOfLoop : List Word := [0x0035f593, 0x18b50863, 0x00150513, 0xfff58593, 0xfe05dae3, 0x00008067]

/-- `li a1, 3; li a2, 0`, and then three rounds -/
private def threeRounds : List Word := [0x00300593, 0x00000613] ++ rounds

/-- `li a2, 0; add a2, a2, a0; add a2, a2, a0; add a2, a2, a0; li a1, 0; mv a0, a2; ret` -/
private def noLoop : List Word :=
  [0x00000613, 0x00a60633, 0x00a60633, 0x00a60633, 0x00000593, 0x00060513, 0x00008067]

/-- `b… a0, a1, 1f; mv a0, a1; 1: ret` for the six conditions -/
private def conditions : List (String × List Word) :=
  [("beq", 0x00b50463), ("bne", 0x00b51463), ("blt", 0x00b54463), ("bge", 0x00b55463),
    ("bltu", 0x00b56463), ("bgeu", 0x00b57463)].map fun (name, branch) =>
      (name, [branch, 0x00058513, 0x00008067])

/-- `li a0, v; li a1, w`, and then each of the conditions. The numbers say which way the run goes. -/
private def decided : List (String × List Word) :=
  -- 1 and 2, 2 and 1, 5 twice, -1 and 1, 1 and -1
  [(0x001, 0x002), (0x002, 0x001), (0x005, 0x005), (0xfff, 0x001), (0x001, 0xfff)].flatMap fun (v, w) =>
    conditions.map fun (name, code) => (s!"{name} with {v} and {w}",
      (0x00000513#32 ||| BitVec.ofNat 32 v <<< 20) :: (0x00000593#32 ||| BitVec.ofNat 32 w <<< 20) :: code)

/-- `choose` with instructions of both sizes: `bne`, `add` and `sub` have 32 bits, and `c.j` and others 16. -/
private def chooseMixed : List Encoded :=
  -- `bne a0, a1, 1f; add a0, a0, a2; c.addi a0, 5; c.j 2f; 1: sub a0, a1, a2; c.addi a0, 5; 2: c.addi a0, 7; c.jr ra`
  [.word 0x00b51663#32, .word 0x00c50533#32, .half 0x0515#16, .half 0xa021#16, .word 0x40c58533#32,
    .half 0x0515#16, .half 0x051d#16, .half 0x8082#16]

/-- The same with 32-bit instructions only -/
private def chooseLong : List Word :=
  [0x00b51863, 0x00c50533, 0x00550513, 0x00c0006f, 0x40c58533, 0x00550513, 0x00750513, 0x00008067]

/-- `addi a1, a0, 40; 1: addi a0, a0, 4; bne a0, a1, 1b; ret` -/
private def pointer : List Word := [0x02850593, 0x00450513, 0xfeb51ee3, 0x00008067]

/-- `addi a1, a0, 40; 1: beq a0, a1, 2f; addi a0, a0, 4; j 1b; 2: ret` -/
private def pointerFirst : List Word := [0x02850593, 0x00b50663, 0x00450513, 0xff9ff06f, 0x00008067]

/-- `beqz a1, 1f; addi a0, a0, 3; j 2f; 1: addi a0, a0, 1; addi a0, a0, 2; 2: ret` -/
private def sameSum : List Word :=
  [0x00058663, 0x00350513, 0x00c0006f, 0x00150513, 0x00250513, 0x00008067]

/-- `addi a1, a0, 4; bltu a0, a1, 1f; mv a0, a1; 1: ret`. The branch is not taken if the sum is too large. -/
private def pointerBelow : List Word := [0x00450593, 0x00b56463, 0x00058513, 0x00008067]

/-- `slt a2, a0, a1; sltu a3, a0, a1; add a0, a0, a2; slti a4, a0, -5; andi a5, a1, 1; srli t0, a1, 31;`
`slli a5, a5, 2; sub a0, a0, a5; sltiu a1, a1, 1; xor a0, a0, t0; add a0, a0, a3; sll a1, a1, a4; ret` -/
private def bits : List Word :=
  [0x00b52633, 0x00b536b3, 0x00c50533, 0xffb52713, 0x0015f793, 0x01f5d293, 0x00279793, 0x40f50533, 0x0015b593,
    0x00554533, 0x00d50533, 0x00e595b3, 0x00008067]

/-- `li a2, 0; li a3, 0; 1: andi t0, a0, 1; add a2, a2, t0; srli a0, a0, 1; addi a3, a3, 1; li t1, 4;`
`bne a3, t1, 1b; mv a0, a2; ret` -/
private def countBits : List Word :=
  [0x00000613, 0x00000693, 0x00157293, 0x00560633, 0x00155513, 0x00168693, 0x00400313, 0xfe6696e3, 0x00060513,
    0x00008067]

/-- `li a2, 3; sltiu a3, a2, 1; sltiu a4, a2, 5; add a0, a0, a3; add a0, a0, a4; ret` -/
private def knownBits : List Word := [0x00300613, 0x00163693, 0x00563713, 0x00d50533, 0x00e50533, 0x00008067]

/--
The numbers in one register at the places after some steps, if one place becomes two at the instructions `split` and
those with different numbers in the registers `apart` do not become one again.
-/
private def after (code : List Encoded) (steps : Nat) (split apart : List Nat) (reg : Nat) :
    Option (List (Option Word)) :=
  let plan : Plan :=
    { steps := [], turns := List.range (code.length + 1), split,
      apart := apart.map fun reg => { first := 0, last := code.length - 1, reg } }
  (followed code steps plan.order).map fun s => s.places.map fun p =>
    match Total.origin s.sums (p.row reg) with
    | (0, number) => some number
    | _ => none

/-- Where one place becomes two, and which number a register has at them then -/
private def becomesTwo : Result := .all <| [
  -- behind `slt a2, a0, a1`
  ("slt", bits, 1, [0], [12], 12, [some 0, some 1]), ("slt, not to do", bits, 1, [1], [12], 12, [none]),
  ("slt, one again", bits, 1, [0], [], 12, [none]),
  -- behind the next one, and behind both, where the place with 1 in `a2` has not gone on yet
  ("sltu", bits, 2, [1], [13], 13, [some 0, some 1]),
  ("slt and sltu", bits, 2, [0, 1], [12, 13], 13, [some 0, some 1, none]),
  -- the instructions from the third on
  ("add", bits, 3, [2], [10], 10, [none]), ("slti", bits, 4, [3], [14], 14, [some 0, some 1]),
  ("andi", bits, 5, [4], [15], 15, [some 0, some 1]), ("srli", bits, 6, [5], [5], 5, [some 0, some 1]),
  -- the place with 0 in `a5` is at the end after 8 more steps, and the other one is behind `slli a5, a5, 2`
  ("slli of a bit", bits, 15, [4], [15], 15, [some 4, some 0]),
  -- `sltiu a3, a2, 1` and `sltiu a4, a2, 5` for a number that is known
  ("sltiu of 3 and 1", knownBits, 2, [1], [13], 13, [some 0]),
  ("sltiu of 3 and 5", knownBits, 3, [2], [14], 14, [some 1])].map
    fun (name, code, steps, split, apart, reg, expected) =>
      let found := after (code : List Word) steps split apart reg
      check s!"{name}: {repr found}" (found == some expected)

/-- The instructions whose result is 0 or 1, and some of the others -/
private def zeroOrOne : Result :=
  let of (code : List Instr) (expected : Option Reg) : List Result := code.map fun i =>
    check s!"{repr i}: {repr (bit? i)}" (bit? i == expected)
  .all <|
    of [.reg .slt 7 1 2, .reg .sltu 7 1 2, .imm .slt 7 1 5, .imm .sltu 7 1 (-1), .imm .and 7 1 1, .imm .srl 7 1 31]
      (some 7) ++
    of [.reg .slt 0 1 2, .reg .sltu 0 1 2, .imm .slt 0 1 5, .imm .sltu 0 1 5, .imm .and 0 1 1, .imm .srl 0 1 31,
      .imm .and 7 1 2, .imm .and 7 1 (-1), .imm .srl 7 1 30, .imm .sra 7 1 31, .imm .sll 7 1 31, .imm .add 7 1 1,
      .reg .and 7 1 1, .reg .srl 7 1 31, .lui 7 1, .load .byteUnsigned 7 1 0, .branch .lt 7 1 8, .jump 8, .ret] none

/-- There is one way through the code, so nothing has a guard and there is nothing to choose. -/
private def oneWay (name : String) (code : List Encoded) : Result :=
  check s!"{name}: more than one way" ((followed code).any (·.facts.all.isEmpty))

/-- There is more than one way, but they end with the same registers in the same rows. -/
private def noChoice (name : String) (code : List Encoded) : Result :=
  check s!"{name}: one way, or something to choose" <| (followed code).any fun s =>
    !s.facts.all.isEmpty && !s.facts.all.any (· matches .choice ..)

def suite : Suite where
  name := "Paths clauses"
  run _ := return Result.all <| [
    oneWay "equal branch on the same register" [0x00a50463, 0x00008067, 0x00008067],
    oneWay "unequal branch on the same register" [0x00a51463, 0x00008067, 0x00008067],
    toTheEnd "absolute" absolute 1000,
    toTheEnd "choose" choose 1000,
    toTheEnd "two returns" twoReturns 1000,
    toTheEnd "nested" nested 200] ++
    conditions.map (fun (name, code) => toTheEnd name code 200) ++
    (("three rounds", threeRounds) :: ("pointer", pointer) :: ("pointer, compared first", pointerFirst) ::
      decided).flatMap (fun (name, code) => [toTheEnd name code 20, oneWay name code]) ++ [
    toTheEnd "same sum" sameSum 200,
    noChoice "same sum" sameSum,
    toTheEnd "pointer below" pointerBelow 200,
    shares "absolute twice" absolute absolute,
    shares "choose turned around" choose chooseTurned,
    shares "two returns and one" twoReturns oneReturn,
    shares "nested twice" nested nested,
    shares "nested turned around" nested nestedTurned,
    shares "loop twice" loop loop 30,
    shares "three rounds and no loop" threeRounds noLoop,
    toTheEnd "both sizes" chooseMixed 500,
    shares "both sizes and one" chooseMixed chooseLong,
    onTheWay "both sizes" chooseMixed 9 20,
    onTheWay "choose" choose 9 20,
    onTheWay "nested" nested 9 20,
    onTheWay "loop" loop 30 10,
    onTheWay "three rounds" threeRounds 14 10,
    anyOrder "absolute" absolute 5 5 20,
    anyOrder "choose" choose 14 20 20,
    anyOrder "two returns" twoReturns 7 10 20,
    anyOrder "nested" nested 20 20 10,
    anyOrder "loop" loop 20 10 10,
    anyOrder "both sizes" chooseMixed 14 10 10,
    toTheEnd "bits" bits 200,
    toTheEnd "bits that are known" knownBits 20,
    anyOrder "bits" bits 40 20 10,
    anyOrder "bits that are known" knownBits 8 5 10,
    anyOrder "count of bits" countBits 60 10 10,
    becomesTwo, zeroOrOne,
    check "loop: still open after 100 steps"
      ((followed loop).any fun s => s.places.any (·.index < loop.length)),
    givenUp 1, givenUp 2, givenUp 3, givenUp 4, givenUp 5,
    oneGivenUp "choose" choose 9 20,
    oneGivenUp "nested" nested 9 20,
    oneGivenUp "loop" loop 20 20,
    check "choose: nothing to give up at the end"
      ((planned choose [100, 100, 100]).any fun s => s.places.map (·.index) == [choose.length]),
    -- srai t0, a0, 31; xor a0, a0, t0; sub a0, a0, t0; ret
    straight "short code" [0x41f55293, 0x00554533, 0x40550533, 0x00008067],
    -- lui a5, 0x12345; addi a5, a5, 0x678; add a0, a0, a5; sltu a1, a0, a1; slli a2, a0, 3; and a0, a0, a2;
    -- or a0, a0, a5; slti a3, a0, -5; xor a0, a0, a3; srai a4, a0, 31; sub a0, a0, a4; add a0, a0, a5; ret
    straight "longer code" [0x123457b7, 0x67878793, 0x00f50533, 0x00b535b3, 0x00351613, 0x00c57533,
      0x00f56533, 0xffb52693, 0x00d54533, 0x41f55713, 0x40e50533, 0x00f50533, 0x00008067],
    givesUp "no code" [],
    -- addi a0, a0, 1
    givesUp "no return" [0x00150513],
    -- j 2f; 1: ret; 2: beq a0, a1, 1b
    leaves "a branch at the end" [0x0080006f, 0x00008067, 0xfeb50ee3] 50,
    -- ecall; ret
    givesUp "an unknown instruction" [0x00000073, 0x00008067],
    -- beq a0, a1, .+16; ret
    leaves "a branch behind the code" [0x00b50863, 0x00008067] 50,
    -- beq a0, a1, .-4; ret
    leaves "a branch before the code" [0xfeb50ee3, 0x00008067] 50,
    -- c.beqz a0, .+4; addi a0, a0, 1; ret
    leaves "a branch into the middle of an instruction" [.half 0xc111#16, 0x00150513, 0x00008067] 50,
    leaves "two ways out" twoWaysOut 200,
    onTheWay "two ways out" twoWaysOut 6 50,
    onTheWay "a way out of each round" outOfLoop 25 20,
    anyOrder "two ways out" twoWaysOut 8 10 10,
    anyOrder "a way out of each round" outOfLoop 25 10 10,
    -- li a0, 1; bnez a0, .+400; ret
    allLeave "a branch that always leads out of the code" [0x00100513, 0x18051863, 0x00008067],
    -- li a0, 1; beqz a0, .+400; ret
    toTheEnd "a branch that never leads out of the code" [0x00100513, 0x18050863, 0x00008067] 20,
    -- beq a0, a1, .+400
    allLeave "a branch with no way that stays" [0x18b50863],
    -- j .+16; ret
    givesUp "a jump behind the code" [0x0100006f, 0x00008067],
    -- c.j .+4; addi a0, a0, 1; ret
    givesUp "a jump into the middle of an instruction" [.half 0xa011#16, 0x00150513, 0x00008067]]

end Tests.Paths
