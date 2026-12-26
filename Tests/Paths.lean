/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Check
import Tests.Suite

/-!
Code with branches, followed along all its ways, on made-up inputs.

That there are right numbers for the rows of `Paths.follow` is a theorem. Which ones they are is worked out
here once more, along the same way through the code. The model says what has to come out.
-/

set_option autoImplicit false

namespace Tests.Paths

open Matchmark Matchmark.Prove Matchmark.Prove.Sat RV32

/-- The numbers in the rows so far, and the rows that hold guards. -/
private structure Numbers where
  rows : Array Word
  guards : List Nat := []

private def Numbers.at (n : Numbers) (q : Nat) : Word := n.rows.getD q 0#32

private def Numbers.add (n : Numbers) (more : List Word) : Numbers :=
  { n with rows := n.rows ++ more.toArray }

/-- What `Paths.arrive` needs: nothing, or what joining puts in new rows, first of all the guard. -/
private def arriveNumbers (s : Paths) (p : Place) (n : Numbers) : Numbers :=
  match s.meeting p with
  | none => n
  | some q => { n.add (q.joinRows p n.at) with guards := n.rows.size :: n.guards }

/-- What `Paths.step` needs. -/
private def stepNumbers (code : List Word) (s : Paths) (n : Numbers) : Numbers :=
  match s.places with
  | [] => n
  | p :: rest =>
    let s := { s with places := rest }
    let r : Regs := fun i => n.at (p.row i.toNat)
    match code[p.index]?.bind decode with
    | none => n
    | some .ret => arriveNumbers s { p with index := code.length } n
    | some (.jump offset) =>
      match target code p.index offset with
      | none => n
      | some index => arriveNumbers s { p with index } n
    | some (.branch c a b offset) =>
      match target code p.index offset, s.condition p c a b with
      | some index, some (taken, s) =>
        let x := read r a
        let y := read r b
        let bit (b : Bool) : Word := if b then 1#32 else 0#32
        let n := n.add <| match c with
          | .eq | .ne => [x ^^^ y, bit (x == y)]
          | .lt | .ge => opRows .slt x y
          | .ltu | .geu => opRows .sltu x y
        let here := p.guard.eval n.at
        let guards := n.rows.size :: (n.rows.size + 1) :: n.guards
        let n := { n.add [bit (here && c.eval x y), bit (here && !c.eval x y)] with guards }
        let (yes, no, fs) := p.split taken index (p.index + 1) s.next
        let s := { s with next := s.next + 2, families := fs ++ s.families }
        arriveNumbers (s.arrive no) yes (arriveNumbers s no n)
      | _, _ => n
    | some i =>
      match Sat.step (s.state p.row) i with
      | none => n
      | some t =>
        arriveNumbers (s.having t) { p with index := p.index + 1, row := t.row } (n.add (newRows r i))

/-- What `Paths.follow` needs. -/
private def followNumbers (code : List Word) : Nat → Paths → Numbers → Numbers
  | 0, _, n => n
  | limit + 1, s, n =>
    if s.places.all (·.index == code.length) then n
    else match s.step code with
      | none => n
      | some next => followNumbers code limit next (stepNumbers code s n)

private def satisfies (rows : Nat → Word) (s : Paths) : Bool :=
  (s.families.all fun f => (List.range f.count).all fun i =>
    f.fixed.any (·.eval rows) ||
      f.moving.any fun l => l.bit + i < 32 && (rows l.row).getLsbD (l.bit + i) == l.value) &&
  s.known.all fun k => rows k.row &&& k.zeros == 0#32 && rows k.row &&& k.ones == k.ones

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

private def begun (code : List Word) : Option Paths := Paths.start code (Sat.start [])

/--
What is wrong after at most `limit` steps with the registers `r`. The clauses have to be true, and exactly one
guard. From that place on the model has to end like from the start.
-/
private def wrong (code : List Word) (limit : Nat) (s after : Paths) (r : Array Word) : Option String :=
  let n := followNumbers code limit s { rows := r }
  let regs (row : Nat → Nat) : Regs := fun i => n.at (row i.toNat)
  let same (a b : Regs) : Bool := (List.range 32).all fun i => read a (.ofNat 5 i) == read b (.ofNat 5 i)
  if n.rows.size ≠ after.next then some s!"{n.rows.size} numbers for {after.next} rows"
  else if !satisfies n.at after then some "a clause is false"
  else match after.places.filter (·.guard.eval n.at), runFor code 1000 0 (regs id) with
    | [p], some e =>
      let last := if p.index = code.length then some (regs p.row)
        else (runFor code 1000 p.index (regs p.row)).map (·.regs)
      if last.any (same · e.regs) then none else some "the place holds wrong registers"
    | _, none => some "the model does not return"
    | here, _ => some s!"{here.length} guards are one"

/-- Follows code to its end, for `count` inputs. -/
private def toTheEnd (name : String) (code : List Word) (count : Nat) : Result :=
  match begun code with
  | none => check s!"{name}: no start" false
  | some s => match s.follow code 100 with
    | none => check s!"{name}: gives up" false
    | some after => Result.all <|
      check s!"{name}: one place at the end" (after.places.map (·.index) == [code.length]) ::
      (List.range count).map fun seed =>
        let found := wrong code 100 s after (input seed)
        check s!"{name}, input {seed}: {found.getD ""}" found.isNone

/-- Stops on the way, after every number of steps up to `limit`. -/
private def onTheWay (name : String) (code : List Word) (limit count : Nat) : Result :=
  Result.all <| (List.range (limit + 1)).flatMap fun steps =>
    match (begun code).bind fun s => (s.follow code steps).map (s, ·) with
    | none => [check s!"{name}: gives up in {steps} steps" false]
    | some (s, after) => (List.range count).map fun seed =>
      let found := wrong code steps s after (input seed)
      check s!"{name}, {steps} steps, input {seed}: {found.getD ""}" found.isNone

/-- With a guard turned around, some clause is false. -/
private def turned (name : String) (code : List Word) (count : Nat) : Result :=
  match (begun code).bind fun s => (s.follow code 100).map (s, ·) with
  | none => check s!"{name}: gives up" false
  | some (s, after) => Result.all <| (List.range count).flatMap fun seed =>
    let n := followNumbers code 100 s { rows := input seed }
    check s!"{name}: has no guards" (!n.guards.isEmpty) ::
      n.guards.map fun q =>
        let other := { n with rows := n.rows.set! q (n.at q ^^^ 1#32) }
        check s!"{name}, input {seed}: the guard in row {q} can be turned around"
          (!satisfies other.at after)

/-- Without a branch there have to be the same rows and clauses as from one instruction after the other. -/
private def straight (name : String) (code : List Word) : Result :=
  let lits (ls : List Lit) := ls.map fun l => (l.row, l.bit, l.value)
  let families (fs : List Family) := fs.map fun f => (f.count, lits f.fixed, lits f.moving)
  let known (ks : List Known) := ks.map fun k => (k.row, k.zeros, k.ones)
  let expected := do (← instructions code).foldlM Sat.step (Sat.start [])
  let found := do (← begun code).follow code 100
  check s!"{name}: not the same as without places" <| match expected, found with
    | some a, some b => families a.families == families b.families && known a.known == known b.known &&
      a.next == b.next && b.places.map (fun p => (List.range 32).map p.row) == [(List.range 32).map a.row]
    | _, _ => false

private def givesUp (name : String) (code : List Word) : Result :=
  check s!"{name}: does not give up" ((begun code).bind (·.follow code 100)).isNone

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

/-- `li a1, 3; li a2, 0; 1: add a2, a2, a0; addi a1, a1, -1; bnez a1, 1b; mv a0, a2; ret` -/
private def loop : List Word :=
  [0x00300593, 0x00000613, 0x00a60633, 0xfff58593, 0xfe059ce3, 0x00060513, 0x00008067]

/-- `b… a0, a1, 1f; mv a0, a1; 1: ret` for the six conditions -/
private def conditions : List (String × List Word) :=
  [("beq", 0x00b50463), ("bne", 0x00b51463), ("blt", 0x00b54463), ("bge", 0x00b55463),
    ("bltu", 0x00b56463), ("bgeu", 0x00b57463)].map fun (name, branch) =>
      (name, [branch, 0x00058513, 0x00008067])

def suite : Suite where
  name := "Paths clauses"
  run := return Result.all <| [
    toTheEnd "absolute" absolute 1000,
    toTheEnd "choose" choose 1000,
    toTheEnd "two returns" twoReturns 1000,
    toTheEnd "nested" nested 200] ++
    conditions.map (fun (name, code) => toTheEnd name code 200) ++ [
    turned "absolute" absolute 50,
    turned "choose" choose 50,
    turned "two returns" twoReturns 50,
    turned "nested" nested 50,
    onTheWay "choose" choose 9 20,
    onTheWay "nested" nested 9 20,
    onTheWay "loop" loop 30 10,
    check "loop: still open after 100 steps"
      (((begun loop).bind (·.follow loop 100)).any fun s => s.places.any (·.index < loop.length)),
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
    givesUp "a branch at the end" [0x0080006f, 0x00008067, 0xfeb50ee3],
    -- ecall; ret
    givesUp "an unknown instruction" [0x00000073, 0x00008067],
    -- beq a0, a1, .+16; ret
    givesUp "a branch behind the code" [0x00b50863, 0x00008067],
    -- beq a0, a1, .-4; ret
    givesUp "a branch before the code" [0xfeb50ee3, 0x00008067],
    -- j .+16; ret
    givesUp "a jump behind the code" [0x0100006f, 0x00008067]]

end Tests.Paths
