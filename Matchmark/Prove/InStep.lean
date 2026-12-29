/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.MemoryDifferent
import Matchmark.Prove.Statement
import Matchmark.Prove.Workshop
import Matchmark.Trusted.ClaimFile

/-!
# Two loops in step

A proof for two loops that go round together: in one *step* the left loop goes `c1` rounds and the right loop `c2`,
and a register says how many steps there are. The proof rests on a *connecting statement* about the state of both
sides at the start of their loops, with `k` steps done. `Returns.together` in `Matchmark/Prove/Loops.lean`
takes it from step to step.

`Matchmark/Prove/Rounds.lean` proves the same lemmas with the SAT solver, from the same statement, for loops with
branches inside, and for loops that a check in front of them can skip. `Loop.of` finds those, and `loops` says where the
sides meet. The search here has three parts:

1. `Shape.of` finds the start of each loop from the code. Only one form is covered: code without branches up to the
   loop, one loop with one way back to its start and one way out, no branch inside the loop other than the one that
   leaves it, and code without branches from there to a `ret`.
2. `Statement.find` runs both sides on a few dozen inputs and writes down the registers each time a side is at the
   start of its loop. The rounds of both sides say how many go in a step. It keeps what holds in all runs: that the
   number of steps is the value of a register at the start, or that value divided by a power of two, registers that
   are a sum of registers at the start plus a constant times `k`, and registers that are equal on both sides. In
   place of a sum of registers, it can take what the code in front of the loop calculates for that register. If
   registers are left over on both sides, it compares them with the sum of the first `k` words that a loop reads and
   with that of the last `k`. Then it starts both loops from states in which the statement holds, with any values in
   the other registers, and drops each part that is false after one step, until what is left is kept by every step.
   Two registers that lose the same value this way may still be equal, which is tried next.
3. `Statement.draft` writes the proof as Lean source: one fact for each instruction on the way, the statement, the
   `start`, `round` and `finish` lemmas, and the verdict. Each lemma follows the instructions one by one with the
   step lemmas of `Loops.lean`, and closes every goal with `simp` and `bv_omega`.

The judge decides whether the proof holds. A wrong statement can only make it fail.
-/

set_option autoImplicit false

namespace Matchmark.Prove.InStep

open RV32
open System (FilePath)

/-- Where the code goes after an instruction on a path: to the next one, or, for a branch or a jump, elsewhere. -/
inductive Way
  | next | taken | notTaken
  deriving DecidableEq, Repr

/-- The instructions on a path, with the way the code goes after each. -/
abbrev Path := List (Nat × Way)

/-- A loop and the code around it, on one side. -/
structure Shape where
  /-- the instruction at the start of the loop -/
  head : Nat
  /-- from the first instruction up to the start of the loop -/
  before : Path
  /-- one round, from the start of the loop back to it -/
  round : Path
  /-- from the start of the loop out of it, up to and including the `ret` -/
  finish : Path
  deriving Repr

/-- The instructions of a piece of code, or why one is not covered. -/
private def decoded (code : List Encoded) : Except String (Array Instr) :=
  code.toArray.mapIdxM fun i e => match e.decode with
    | some x => .ok x
    | none => .error s!"the model does not cover instruction {i + 1}"

/-- Instructions from `first` up to and not including `stop`, none of which may branch, jump or return. -/
private def straight (code : Array Instr) (first stop : Nat) (what : String) : Except String Path :=
  (List.range' first (stop - first)).mapM fun i => match (code[i]? : Option Instr) with
    | some (.branch ..) | some (.jump ..) => .error s!"{what} has a branch or a jump"
    | some .ret => .error s!"{what} returns"
    | some _ => .ok (i, .next)
    | none => .error s!"{what} runs past the end of the code"

/--
Finds the loop in a piece of code, or says why the code does not have the form that `InStep` covers: straight code,
one loop with one way out, and straight code that ends with `ret`.
-/
def Shape.of (code : List Encoded) : Except String Shape := do
  let instrs ← decoded code
  let jumps := (List.range instrs.size).filterMap fun i => match (instrs[i]? : Option Instr) with
    | some (.branch _ _ _ offset) | some (.jump offset) => (target code i offset).map (i, ·)
    | _ => none
  let back := jumps.filter fun (i, t) => t ≤ i
  let (last, head) ← match back with
    | [one] => pure one
    | [] => throw "it has no loop"
    | _ => throw "it has more than one way back to an earlier instruction"
  let before ← straight instrs 0 head "the code before the loop"
  -- the branches inside the loop that leave it
  let mut exits : List (Nat × Nat) := []
  for i in List.range' head (last - head) do
    match (instrs[i]? : Option Instr) with
    | some (.branch _ _ _ offset) =>
      match target code i offset with
      | some t => if t > last then exits := exits ++ [(i, t)] else throw "a branch inside the loop stays in it"
      | none => throw "a branch inside the loop leads nowhere"
    | some (.jump _) => throw "the loop has a jump inside"
    | some .ret => throw "the loop returns from inside"
    | _ => pure ()
  let lastIsJump := match (instrs[last]? : Option Instr) with | some (.jump _) => true | _ => false
  -- where the code goes on after the loop, and the path from the start of the loop to there
  let (out, toOut) ← match exits, lastIsJump with
    | [(i, t)], true =>
      pure (t, (List.range' head (i - head)).map (·, Way.next) ++ [(i, Way.taken)])
    | [], false => pure (last + 1, (List.range' head (last - head)).map (·, Way.next) ++ [(last, Way.notTaken)])
    | [], true => throw "the loop has no way out"
    | _, _ => throw "the loop has more than one way out"
  let round := (List.range' head (last + 1 - head)).map fun i =>
    if exits.any (·.1 == i) then (i, Way.notTaken) else if i == last then (i, Way.taken) else (i, Way.next)
  let some stop := (List.range' out (instrs.size - out)).find? fun i => (instrs[i]? : Option Instr) == some .ret
    | throw "the code after the loop does not get to a `ret`"
  let after ← straight instrs out stop "the code after the loop"
  return { head, before, round, finish := toOut ++ after ++ [(stop, .next)] }

/-- A loop with any forward branches in it and around it: what the connecting statement needs to know. -/
structure Loop where
  /-- the instruction that every round starts at, which is where the sides meet -/
  head : Nat
  /-- the instructions on the ways from the first one to the start of the loop -/
  before : List Nat
  /-- the instructions on the ways from the start of the loop back to it -/
  round : List Nat
  /-- the only instruction from which a round goes back to its start, if there is only one -/
  back : Option Nat := none
  /-- whether the code can return without getting to the loop -/
  skipped : Bool := false
  /-- if the sides first meet with one step done: the rounds that are done when this side first gets to `head` -/
  behind : Option Nat := none
  deriving Repr

def Shape.loop (s : Shape) : Loop :=
  { head := s.head, before := s.before.map (·.1), round := s.round.map (·.1) }

/-- The instructions that can come right after instruction `i`. -/
private def nexts (code : List Encoded) (instrs : Array Instr) (i : Nat) : List Nat :=
  let after := match (instrs[i]? : Option Instr) with
    | some (.branch _ _ _ offset) => [i + 1] ++ (target code i offset).toList
    | some (.jump offset) => (target code i offset).toList
    | some .ret | none => []
    | some _ => [i + 1]
  after.filter (· < instrs.size)

/-- The instructions that `todo` leads to, itself included, nearest first. The ways end at `stop`. -/
private def reached (next : Nat → List Nat) (size : Nat) (stop : Option Nat) (todo : List Nat) : List Nat := Id.run do
  let mut seen : List Nat := []
  let mut todo := todo
  for _ in [:size + 1] do
    todo := (todo.filter fun i => !seen.contains i && some i != stop).eraseDups
    if todo.isEmpty then break
    seen := seen ++ todo
    todo := todo.flatMap next
  return seen

/-- A loop whose rounds start at instruction `head`. Every way round has to go through that instruction. -/
private def Loop.at (code : List Encoded) (instrs : Array Instr) (head : Nat) : Except String Loop := do
  let next := nexts code instrs
  let reached := reached next instrs.size
  if (reached none [0]).any fun i => i != head && (reached (some head) (next i)).contains i then
    throw "it has more than one loop"
  let toHead (i : Nat) := (reached none [i]).contains head
  let before := reached (some head) [0]
  let round := head :: (reached (some head) (next head)).filter toHead
  return {
    head, round
    before := before.filter toHead
    back := match round.filter fun i => (next i).contains head with | [i] => some i | _ => none
    skipped := before.any fun i => (instrs[i]? : Option Instr) == some .ret }

/--
Where the loops among these instructions start, for each the first instruction of it that the code gets to. `nodes` has
the instructions in the order in which the code gets to them. Inside a loop, those that do not go through its start are
next.
-/
private def startsIn (next : Nat → List Nat) (size : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | fuel + 1, nodes =>
    let ways (i : Nat) := reached (fun j => (next j).filter nodes.contains) size none ((next i).filter nodes.contains)
    match nodes.find? fun i => (ways i).contains i with
    | none => []
    | some head =>
      let around := (ways head).filter fun i => (ways i).contains head
      head :: startsIn next size fuel (around.filter (· != head)) ++
        startsIn next size fuel (nodes.filter (!around.contains ·))

/-- The instructions at which the loops of a piece of code start. Code that the model does not cover has none. -/
def loopStarts (code : List Encoded) : List Nat :=
  match decoded code with
  | .error _ => []
  | .ok instrs =>
    let next := nexts code instrs
    (startsIn next instrs.size instrs.size (reached next instrs.size none [0])).mergeSort

/-- Says which loops could not be matched, if both sides have one. -/
def unmatched (c : Claim) : Option String :=
  let named (side : String) (starts : List Nat) : Option String :=
    match starts.map fun i => toString (i + 1) with
    | [] => none
    | [one] => some s!"the loop at instruction {one} of the {side} code"
    | many => some s!"the loops at instructions {", ".intercalate many.dropLast} and {many.getLast!} of the {side} code"
  match named "left" (loopStarts c.left), named "right" (loopStarts c.right) with
  | some left, some right => some s!"The search could not match {left} with {right}."
  | _, _ => none

/--
Finds the only loop in a piece of code, or says why there is none. The loop starts at its first instruction that the
code gets to, which may be the test at its end.
-/
def Loop.of (code : List Encoded) : Except String Loop := do
  let instrs ← decoded code
  let next := nexts code instrs
  let all := reached next instrs.size none [0]
  let some head := all.find? fun i => (reached next instrs.size none (next i)).contains i | throw "it has no loop"
  Loop.at code instrs head

/--
The same loop, for sides that first meet with one step done. A side that gets to its loop on every way does so before
its first round. One that may return before that meets the other at the end of its rounds: as a compiler writes a loop,
the check in front of it leads into the first round, and the test is at the end.
-/
def Loop.afterStep (code : List Encoded) (loop : Loop) : Except String Loop := do
  let some back := loop.back | throw "the loop behind a check goes back to its start from more than one place"
  if !loop.skipped then return { loop with behind := some 0 }
  return { ← Loop.at code (← decoded code) back with back, behind := some 1 }

/-- The loops of both sides, or why they are not covered. -/
def loops (c : Claim) : Except String (Loop × Loop) := do
  let side (name : String) (code : List Encoded) (find : List Encoded → Except String Loop) :=
    (find code).mapError (s!"the {name} code is not covered: " ++ ·)
  let left ← side "left" c.left Loop.of
  let right ← side "right" c.right Loop.of
  if !left.skipped && !right.skipped then return (left, right)
  return (← side "left" c.left (Loop.afterStep · left), ← side "right" c.right (Loop.afterStep · right))

/-! ## The statement -/

/-- The registers that these instructions write, `x0` left out. -/
def writtenOn (code : List Encoded) (indices : List Nat) : List Reg :=
  let regs := indices.filterMap fun i => (code[i]?.bind Encoded.decode).map Fast.written
  ((regs.filter (· ≠ 0#5)).eraseDups).mergeSort (·.toNat ≤ ·.toNat)

/-- Whether the code has a store anywhere. -/
def stores (code : List Encoded) : Bool :=
  code.any fun e => match e.decode with | some (.store ..) => true | _ => false

/-! ## Runs -/

private def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- Registers that are read from an array. -/
private def ofArray (values : Array Word) (i : Reg) : Word := values[i.toNat]!

/-- The registers as an array, so that reading one later does not go through every write before. -/
private def table (r : Regs) : Array Word := Array.ofFn fun (i : Fin 32) => r (BitVec.ofNat 5 i)

/--
An input for test run number `n` that meets the conditions of the claim, if this one does. Registers get random
values, rounded down to a multiple where a condition asks for one. A register that has to be below a number gets one of
the 13 lowest values that the conditions allow if `short`, so that loops whose rounds it counts end soon. Memory holds
random bytes, except where the claim gives numbers.
-/
def sample (c : Claim) (n : Nat) (short : Bool) : Option State :=
  let random (i : Nat) := mix (UInt64.ofNat (1000003 * n + i))
  let value (i : Nat) : Word := Id.run do
    let reg := BitVec.ofNat 5 i
    let mut v := BitVec.ofNat 32 (random i).toNat
    for cond in c.assume do
      match cond with
      | .below r limit => if r = reg then
          v := .ofNat 32 (v.toNat % (if short then min limit.toNat (13 * multipleOf c.assume r) else limit.toNat))
      | _ => pure ()
    v := inRange c.assume reg v
    for cond in c.assume do
      match cond with
      | .multipleOf r m => if r = reg then v := v - .ofNat 32 (v.toNat % m)
      | .eq r x => if r = reg then v := x
      | _ => pure ()
    return v
  let regs := ofArray (Array.ofFn fun (i : Fin 32) => if i.val = 0 then 0#32 else value i.val)
  let salt := random 99
  let known : Std.HashMap Word (BitVec 8) := .ofList (knownBytes c regs)
  let mem : Mem := fun a => known.getD a (.ofNat 8 (mix (UInt64.ofNat a.toNat ^^^ salt)).toNat)
  if c.Allows ⟨regs, mem⟩ then some ⟨regs, mem⟩ else none

/-- Whether the proof with `simp` and `bv_omega` can be about this value: it adds, subtracts and shifts by a number. -/
def Expr.plain : Expr → Bool
  | .reg _ | .const _ => true
  | .count _ => false
  | .op o a b => (o = .add || o = .sub) && a.plain && b.plain
  | .imm o a _ => (o = .add || o = .sll || o = .srl) && a.plain

/-- Runs code from the first instruction, and gives the states each time it is at `head`, if it returns. -/
def visits (code : List Encoded) (parts : List Region) (head : Nat) (s : State) (limit : Nat) :
    Option (List State) := Id.run do
  let mut index := 0
  let mut s := s
  let mut seen : Array State := if head = 0 then #[s] else #[]
  for _ in [:limit] do
    match step code parts index s with
    | some (.at i s') =>
      index := i
      let values := table s'.regs
      s := ⟨ofArray values, s'.mem⟩
      if i = head then seen := seen.push s
    | some (.exit _) => return some seen.toList
    | none => return none
  return none

/-- Runs code from an instruction until it has come to `head` this many times, if it does. -/
def runTo (code : List Encoded) (parts : List Region) (head times : Nat) (first : Nat) (s : State) (limit : Nat) :
    Option State := Id.run do
  let mut index := first
  let mut s := s
  let mut left := times
  for _ in [:limit] do
    if left = 0 then return some s
    match step code parts index s with
    | some (.at i s') =>
      let values := table s'.regs
      s := ⟨ofArray values, s'.mem⟩
      if i = head then left := left - 1
      index := i
    | _ => return none
  return none

/-- The numbers by which a register can be multiplied in a value: small powers of two and their negatives. -/
private def factors : List Word := [1, 2, 4, 8, 0xffffffff, 0xfffffffe, 0xfffffffc, 0xfffffff8].map (BitVec.ofNat 32)

private def allRegs : List Reg := (List.range' 1 31).map (BitVec.ofNat 5)

/-! ### What the code in front of a loop calculates -/

/-- `o` on two calculated values, worked out if both are numbers. -/
private def Expr.combine (o : Op) : Expr → Expr → Expr
  | .const a, .const b => .const (o.eval a b)
  | a, .const b => if b = 0#32 && (o = .add || o = .or) then a else .imm o a b
  | a, b => if o = .add && a = .const 0#32 then b else .op o a b

private def Expr.size : Expr → Nat
  | .reg _ | .count _ | .const _ => 1
  | .op _ a b => a.size + b.size + 1
  | .imm _ a _ => a.size + 1

/--
What each register holds when a run has come to `head` this many times, calculated from the registers at the start. A
register has no value here if it comes from memory, or if its calculation is long.
-/
def calculated (code : List Encoded) (parts : List Region) (head times : Nat) (s : State) (limit : Nat) :
    Option (Array (Option Expr)) := Id.run do
  let mut index := 0
  let mut s := s
  let mut left := times
  let mut values : Array (Option Expr) := Array.ofFn fun (i : Fin 32) =>
    some (if i.val = 0 then .const 0#32 else .reg (.ofNat 5 i.val))
  for _ in [:limit] do
    if left = 0 then return some values
    let value (i : Reg) : Option Expr := values[i.toNat]!
    let written : Option (Reg × Option Expr) := match code[index]?.bind Encoded.decode with
      | some (.reg op rd rs1 rs2) => some (rd, do return .combine op (← value rs1) (← value rs2))
      | some (.imm op rd rs1 w) => some (rd, do return .combine op (← value rs1) (.const w))
      | some (.lui rd w) => some (rd, some (.const w))
      | some (.load _ rd ..) => some (rd, none)
      | _ => none
    if let some (rd, e) := written then
      if rd ≠ 0#5 then values := values.set! rd.toNat (e.filter (·.size ≤ 32))
    match step code parts index s with
    | some (.at i s') =>
      let registers := table s'.regs
      s := ⟨ofArray registers, s'.mem⟩
      if i = head then left := left - 1
      index := i
    | _ => return none
  return none

/-- Sums of registers to try for a value that starts at the same place in each run, simplest first. -/
private def bases (reg : Reg) : List (List Term) :=
  let one (y : Reg) : Term := { value := .reg y }
  [[]] ++ [[one reg]] ++ (allRegs.filter (· ≠ reg)).map (fun y => [one y]) ++
    (allRegs.flatMap fun z => (factors.filter (· ≠ 1#32)).map fun factor => [{ factor, value := .reg z }]) ++
    allRegs.flatMap fun y => (allRegs.filter (· ≠ y)).flatMap fun z =>
      factors.map fun factor => [one y, { factor, value := .reg z }]

/--
A value for a register that fits all runs. Each run is the input and the register's value at each start of the loop,
where `first` steps are done the first time. `front` is what the code in front of the loop puts in the register, if that
is known. It is tried last.
-/
def linearFor (reg : Reg) (first : Nat) (runs : List (Regs × List Word)) (front : Option Expr := none) :
    Option Linear := do
  let some (_, a :: b :: _) := runs.find? (·.2.length ≥ 2) | none
  let perRound := b - a
  let fits := runs.all fun (_, values) =>
    values.zipIdx.all fun (v, k) => v == (values.head?.getD 0#32) + perRound * .ofNat 32 k
  unless fits do none
  let starts := runs.filterMap fun (s, values) => values.head?.map (s, ·)
  let (s0, v0) ← starts.head?
  bases reg ++ front.toList.map (fun e => ([{ value := e }] : List Term)) |>.findSome? fun terms =>
    let v : Linear := { terms, perRound }
    let v := { v with constant := v0 - v.eval s0 fun _ => 0#32 }
    if starts.all fun (s, start) => v.eval s (fun _ => 0#32) == start then
      some { v with constant := v.constant - perRound * .ofNat 32 first }
    else none

/--
The addresses that instruction `at'` loads from in a run from the first instruction, in order, if the code returns.
-/
def addresses (code : List Encoded) (parts : List Region) (at' : Nat) (s : State) (limit : Nat) :
    Option (List Word) := Id.run do
  let some (.load _ _ rs1 offset) := code[at']?.bind Encoded.decode | return none
  let mut index := 0
  let mut s := s
  let mut seen : Array Word := #[]
  for _ in [:limit] do
    if index = at' then seen := seen.push (read s.regs rs1 + offset)
    match step code parts index s with
    | some (.at i s') =>
      index := i
      let values := table s'.regs
      s := ⟨ofArray values, s'.mem⟩
    | some (.exit _) => return some seen.toList
    | none => return none
  return none

/--
The address of the first word, if each run goes through words one after another. Each run is the input and the
addresses, from the first word to the last or from the last to the first.
-/
def firstWord (runs : List (Regs × List Word)) : Option Linear := do
  let up (runs : List (Regs × List Word)) := (linearFor 0#5 0 runs).filter (·.perRound = 4#32)
  let v ← up runs <|> up (runs.map fun (s, addresses) => (s, addresses.reverse))
  return { v with perRound := 0#32 }

/--
A value with a sum of words in it that fits all runs. Each run is the input, the register's value at each start of a
step, where `first` steps are done the first time, and the sums of the first words, from that of none on.
-/
def sumFor (reg : Reg) (first : Nat) (runs : List (Regs × List Word × Array Word)) : Option Linear :=
  [(1#32, 0#32), (0#32, 1#32), (0xffffffff#32, 0#32), (0#32, 0xffffffff#32)].findSome? fun (forward, backward) =>
    let rest := runs.map fun (s, values, sums) =>
      let steps := sums.size - 1
      (s, (values.zipIdx first).map fun (v, k) =>
        v - forward * sums[k]! - backward * (sums[steps]! - sums[steps - k]!))
    (linearFor reg first rest).map ({ · with forward, backward })

/-- How many test runs the statement is taken from, and how many states it is tried on. -/
def runCount : Nat := 32

/--
A state that a statement is tried on: the start of the code, and for a step also the number of steps done with the
sums of words there, and the registers of both sides at the start of their loops. Without those, the trial is about the
way up to the loops. The sums can be any numbers: a trial does not add up the words before the step.
-/
structure Trial where
  start : State
  inside : Option (Now × Regs × Regs)

/--
The registers of a side in a trial, with those that a fact names changed so that the statement holds: a register on
the right that is the same as one on the left gets the value from there.
-/
def Statement.fit (st : Statement) (s : Regs) (now : Now) (l r : Regs) (right : Bool) (i : Reg) : Word :=
  if i ∉ (if right then st.rightWritten else st.leftWritten) then read s i else
  match st.facts.find? fun
    | .linear side reg _ => side == right && reg == i
    | .same a b => if right then b == i else a == i with
  | some (.linear _ _ v) => v.eval s now
  | some (.same a _) => read l a
  | none => read (if right then r else l) i

/-- The numbers that the facts use after one more step. -/
def Statement.next (st : Statement) (s : State) (now : Now) : Now :=
  let k := now .done + 1#32
  let word (i : Word) : Word := match st.words with
    | some first => readMem s.mem ((first.eval s.regs fun _ => 0#32) + 4#32 * i) 4
    | none => 0#32
  let steps : Word := .ofNat 32 ((read s.regs st.rounds).toNat / 2 ^ st.shift)
  fun c => match c with
    | .done => k
    | .forward => now .forward + word (now .done)
    | .backward => now .backward + word (steps - k)

/--
How many more times each side comes to the start of its loop after the first time until one step is done, if the sides
first meet there.
-/
def Statement.ahead (st : Statement) (left right : Loop) : Option (Nat × Nat) := do
  return (st.leftRounds - (← left.behind), st.rightRounds - (← right.behind))

/-- The facts that are false at the end of a trial. -/
def Statement.broken (st : Statement) (c : Claim) (left right : Loop) (t : Trial) : Except String (List Fact) := do
  let s := t.start
  let parts := c.parts s.regs
  let run (code : List Encoded) (loop : Loop) (times first : Nat) (regs : Regs) :=
    runTo code parts loop.head times first ⟨ofArray (table regs), s.mem⟩ (4096 * (times + 1))
  let (l, r, now) : State × State × Now ← match t.inside with
    | none =>
      let ahead := st.ahead left right
      let (onLeft, onRight) := ahead.getD (0, 0)
      let way (code : List Encoded) (loop : Loop) (more : Nat) :=
        run code loop (more + if loop.head = 0 then 0 else 1) 0 s.regs
      let (some l, some r) := (way c.left left onLeft, way c.right right onRight)
        | throw "a run does not get to the start of both loops"
      let none : Now := fun _ => 0#32
      pure (l, r, if ahead.isSome then st.next s none else none)
    | some (now, l, r) =>
      let (some l', some r') := (run c.left left st.leftRounds left.head (st.fit s.regs now l r false),
          run c.right right st.rightRounds right.head (st.fit s.regs now l r true))
        | throw "a round from a state in which the statement holds does not get back to the start of both loops"
      pure (l', r', st.next s now)
  return st.facts.filter fun f => !f.Holds s.regs now l.regs r.regs

/-- Steps from any place in the loops, with random values in the registers. -/
def randomTrials (st : Statement) (c : Claim) : List Trial :=
  (List.range runCount).filterMap fun n => do
    let s ← sample c (n + 5000) false
    let total := (read s.regs st.rounds).toNat / 2 ^ st.shift
    if total = 0 then none
    let k : Word := .ofNat 32 ((mix (UInt64.ofNat (n + 7000))).toNat % total)
    let noise (side : Nat) (i : Reg) : Word := .ofNat 32 (mix (UInt64.ofNat (n * 97 + side * 31 + i.toNat))).toNat
    let sum (i : Nat) : Word :=
      if st.words.isSome then .ofNat 32 (mix (UInt64.ofNat (n * 89 + i + 9000))).toNat else 0#32
    let now : Now := fun | .done => k | .forward => sum 0 | .backward => sum 1
    return ⟨s, some (now, noise 0, noise 1)⟩

/-- Runs code from an instruction until it returns, if it does. -/
private def runOut (code : List Encoded) (parts : List Region) (first : Nat) (s : State) (limit : Nat) :
    Option Regs := Id.run do
  let mut index := first
  let mut s := s
  for _ in [:limit] do
    match step code parts index s with
    | some (.at i s') =>
      let values := table s'.regs
      s := ⟨ofArray values, s'.mem⟩
      index := i
    | some (.exit e) => return some e.regs
    | none => return none
  return none

/--
A register that can differ at the end although the statement holds with all steps done, so that there is no proof from
it. The registers that the statement leaves open have random values here, and the two sums are any number, the same one.
-/
def Statement.open? (st : Statement) (c : Claim) (left right : Loop) : Option Reg :=
  (List.range runCount).findSome? fun n => do
    let s ← sample c (n + 5000) false
    let steps := (read s.regs st.rounds).toNat / 2 ^ st.shift
    if steps = 0 && left.behind.isSome then none
    let noise (side : Nat) (i : Reg) : Word := .ofNat 32 (mix (UInt64.ofNat (n * 97 + side * 31 + i.toNat))).toNat
    let sum : Word := .ofNat 32 (mix (UInt64.ofNat (n * 89 + 9000))).toNat
    let now : Now := fun | .done => .ofNat 32 steps | .forward | .backward => sum
    let out (code : List Encoded) (loop : Loop) (right : Bool) :=
      runOut code (c.parts s.regs) loop.head
        ⟨ofArray (table (st.fit s.regs now (noise 0) (noise 1) right)), s.mem⟩ 4096
    let l ← out c.left left false
    let r ← out c.right right true
    allRegs.find? fun i => !c.mayDiffer.contains i && read l i != read r i

/--
For registers whose values are dropped on both sides: they may still be equal, if the values were. A count of words
that no test run comes across is 0 in all runs, and only the same on both sides otherwise.
-/
def pairsOf (dropped : List Fact) : List Fact := Id.run do
  let values (right : Bool) := dropped.filterMap fun
    | .linear side reg v => if side == right then some (reg, v) else none
    | .same .. => none
  let mut free := values true
  let mut pairs := []
  for (a, v) in values false do
    let candidates := free.filter (·.2 == v)
    if let some (b, _) := candidates.find? (·.1 == a) <|> candidates.head? then
      pairs := pairs ++ [.same a b]
      free := free.filter (·.1 != b)
  return pairs

/--
Drops the facts that one of the trials breaks, until what is left holds in all of them. Two values that are dropped
leave at most one fact, so the statement gets smaller each time.
-/
def Statement.prune (st : Statement) (c : Claim) (left right : Loop) (trials : List Trial) :
    Except String Statement := do
  let mut st := st
  for _ in [:st.facts.length + 1] do
    let mut kept := st
    for t in trials do
      let broken ← kept.broken c left right t
      kept := { kept with facts := kept.facts.filter (· ∉ broken) }
    kept := { kept with facts := kept.facts ++ pairsOf (st.facts.filter (· ∉ kept.facts)) }
    if kept.facts.length = st.facts.length then break
    st := kept
  let sums := st.facts.any fun | .linear _ _ v => v.sums | .same .. => false
  return if sums then st else { st with words := none }

/-- How many rounds a side goes in a step at most. -/
def mostRounds : Nat := 16

/-- How many rounds each side goes in a step, from how many it went in each run. -/
def ratio (counts : List (Nat × Nat)) : Except String (Nat × Nat) := do
  let some (a, b) := counts.find? fun (a, b) => a + b ≥ 2 | throw "no test run went round twice"
  let (left, right) := (a / a.gcd b, b / a.gcd b)
  let apart (a b : Nat) := s!"the loops are not in step: in a test run they went {a} and {b} rounds"
  if left = 0 || right = 0 || max left right > mostRounds then throw (apart a b)
  if let some (a, b) := counts.find? fun (a, b) => right * a ≠ left * b then throw (apart a b)
  return (left, right)

/-- One of `n` elements, beginning with the first. -/
private def every {α : Type} (n : Nat) (l : List α) : List α :=
  l.zipIdx.filterMap fun (x, i) => if i % n = 0 then some x else none

/--
Looks for sums of words in the registers `left` and `right`, about which nothing else is known. The words are those that
a load in one of the loops goes through, one in each round. The result has their first address and a fact for each
register that is such a sum, if there is one on both sides. `runs` has the states at the start of each step, where
`before` steps are done the first time.
-/
def sumFacts (c : Claim) (loops : Loop × Loop) (before : Nat) (left right : List Reg)
    (runs : List (State × List State × List State)) : Option (Linear × List Fact) :=
  if left.isEmpty || right.isEmpty then none else
  let loads (code : List Encoded) (loop : Loop) := loop.round.filterMap fun i =>
    match code[i]?.bind Encoded.decode with
    | some (.load .word ..) => some (code, i)
    | _ => none
  (loads c.left loops.1 ++ loads c.right loops.2).findSome? fun (code, i) => do
    let first ← firstWord (← runs.mapM fun (s, l, _) => do
      let words ← addresses code (c.parts s.regs) i s 4096
      if words.length + 1 = l.length + before then some (s.regs, words) else none)
    let runs := runs.map fun (s, l, r) =>
      let address := first.eval s.regs fun _ => 0#32
      (s.regs, l, r, (Array.range (l.length + before)).map (wordsSum s.mem address))
    let facts (right : Bool) (regs : List Reg) : List Fact := regs.filterMap fun reg =>
      (sumFor reg before (runs.map fun (s, l, r, sums) => (s, (if right then r else l).map (read ·.regs reg), sums))).map
        (.linear right reg)
    let (onLeft, onRight) := (facts false left, facts true right)
    if onLeft.isEmpty || onRight.isEmpty then none else some (first, onLeft ++ onRight)

/--
Takes the connecting statement from test runs of both sides. The values in it that the code in front of a loop
calculates, and that are no sum of registers, are those that `only` allows.
-/
def Statement.find (c : Claim) (left right : Loop) (only : Expr → Bool := Expr.plain) : Except String Statement := do
  let runs := (List.range runCount).filterMap fun n => do
    let s ← sample c n true
    let parts := c.parts s.regs
    let l ← visits c.left parts left.head s 4096
    let r ← visits c.right parts right.head s 4096
    return (s, l, r)
  if runs.length < runCount / 2 then throw "too few test runs met the conditions and returned"
  -- the steps that are done when both sides first meet
  let first := if left.behind.isSome then 1 else 0
  if first = 0 && runs.any fun (_, l, r) => l.isEmpty || r.isEmpty then
    throw "a test run did not get to the start of both loops"
  let rounds (loop : Loop) (states : List State) := states.length + loop.behind.getD 0 - 1
  let (leftRounds, rightRounds) ← ratio (runs.map fun (_, l, r) => (rounds left l, rounds right r))
  -- the states at the start of each step
  let steps (loop : Loop) (rounds : Nat) (states : List State) :=
    every rounds (states.drop (first * (rounds - loop.behind.getD 0)))
  let runs := runs.map fun (s, l, r) => (s, steps left leftRounds l, steps right rightRounds r)
  unless runs.any fun (_, l, _) => l.length ≥ 3 do throw "no test run went round twice"
  let leftWritten := writtenOn c.left (left.before ++ left.round)
  let rightWritten := writtenOn c.right (right.before ++ right.round)
  let counted (shift : Nat) (rounds : Reg) : Option Statement :=
    let st : Statement := { rounds, facts := [], sameMemory := stores c.left || stores c.right, leftWritten,
                            rightWritten, shift, leftRounds, rightRounds }
    let counts := runs.all fun (s, l, _) => (read s.regs rounds).toNat = 2 ^ shift * (l.length + first - 1)
    if st.whole c.assume && counts then some st else none
  let some st := (List.range 32).findSome? fun shift => allRegs.findSome? (counted shift)
    | throw "the number of rounds does not come from a register at the start"
  let series (right : Bool) (reg : Reg) : List (Regs × List Word) :=
    runs.map fun (s, l, r) => (s.regs, (if right then r else l).map (read ·.regs reg))
  -- what the way to the first step calculates, in a run that has one
  let fronts (code : List Encoded) (loop : Loop) (rounds : Nat) : Array (Option Expr) :=
    let times := first * (rounds - loop.behind.getD 0) + if loop.head = 0 then 0 else 1
    ((runs.find? (·.2.1.length ≥ 2)).bind fun (s, _) => calculated code (c.parts s.regs) loop.head times s 4096).getD #[]
  let (leftFronts, rightFronts) := (fronts c.left left leftRounds, fronts c.right right rightRounds)
  let linear (right : Bool) (written : List Reg) : List Fact :=
    written.filterMap fun reg =>
      let front := ((if right then rightFronts else leftFronts)[reg.toNat]?.join).filter only
      (linearFor reg first (series right reg) front).map (.linear right reg)
  let onLeft := linear false leftWritten
  let onRight := linear true rightWritten
  let fixed (facts : List Fact) (reg : Reg) := facts.any fun | .linear _ x _ => x == reg | _ => false
  let otherLeft := leftWritten.filter (!fixed onLeft ·)
  let otherRight := rightWritten.filter (!fixed onRight ·)
  let mut same : List Fact := []
  for a in otherLeft do
    let free := otherRight.filter fun b => !same.any fun | .same _ y => y == b | _ => false
    let candidates := (free.filter (· == a)) ++ free.filter (· != a)
    if let some b := candidates.find? fun b => runs.all fun (_, l, r) =>
        (l.zip r).all fun (x, y) => read x.regs a == read y.regs b then
      same := same ++ [.same a b]
  let st := { st with facts := onLeft ++ onRight ++ same }
  -- the words of a sum are those of the input, which the code must not change
  let st := if leftRounds ≠ 1 || rightRounds ≠ 1 || st.sameMemory then st else
    let free (right : Bool) := (if right then otherRight else otherLeft).filter fun reg =>
      !same.any fun | .same a b => (if right then b else a) == reg | _ => false
    match sumFacts c (left, right) first (free false) (free true) runs with
    | some (first, sums) => { st with facts := st.facts ++ sums, words := some first }
    | none => st
  let st ← st.prune c left right (randomTrials st c)
  if let some reg := st.open? c left right then
    throw s!"what test runs show about the start of each step does not say that {ClaimFile.regName reg} is the same at the end"
  return st

/-! ## The proof as Lean source -/

/-- A number of 32 bits: small ones in decimal. -/
def num (w : Word) : String := if w.toNat < 65536 then s!"{w.toNat}#32" else s!"0x{w.toHex}#32"

private def reg (r : Reg) : String := Challenge.reg r

def short {α : Type} [Repr α] (x : α) : String :=
  "." ++ ((reprStr x).splitOn ".").getLast!

/-- An instruction as Lean source, as `Encoded.decode` gives it. -/
def instrSource : Instr → String
  | .reg op rd rs1 rs2 => s!"(.reg {short op} {reg rd} {reg rs1} {reg rs2})"
  | .imm op rd rs1 v => s!"(.imm {short op} {reg rd} {reg rs1} {num v})"
  | .lui rd v => s!"(.lui {reg rd} {num v})"
  | .branch c a b offset => s!"(.branch {short c} {reg a} {reg b} {num offset})"
  | .jump offset => s!"(.jump {num offset})"
  | .load op rd rs1 offset => s!"(.load {short op} {reg rd} {reg rs1} {num offset})"
  | .store op rs1 rs2 offset => s!"(.store {short op} {reg rs1} {reg rs2} {num offset})"
  | .ret => ".ret"

/-- A calculated value as Lean source. Those that are not `plain` have the operation in it by its name. -/
def Expr.source (k : String) : Expr → String
  | .reg r => s!"read s.regs {Challenge.reg r}"
  | .count .done => k
  | .count c => short c
  | .const w => num w
  | .op .add a b => s!"({a.source k} + {b.source k})"
  | .op .sub a b => s!"({a.source k} - {b.source k})"
  | .op o a b => s!"Op.eval {short o} ({a.source k}) ({b.source k})"
  | .imm o a w =>
    match o with
    | .add => s!"({a.source k} + {num w})"
    | .sll => s!"({num (.ofNat 32 (2 ^ (w.toNat % 32)))} * {a.source k})"
    | .srl => s!"({a.source k} >>> {w.toNat % 32})"
    | _ => s!"Op.eval {short o} ({a.source k}) {num w}"

def Linear.source (v : Linear) (k : String) : String :=
  let terms := v.terms.map fun t =>
    if t.factor = 1#32 then t.value.source k else s!"{num t.factor} * {t.value.source k}"
  let constant := if v.constant = 0#32 then [] else [num v.constant]
  let perRound := if v.perRound = 0#32 then [] else if v.perRound = 1#32 then [k] else [s!"{num v.perRound} * {k}"]
  match terms ++ constant ++ perRound with
  | [] => "0#32"
  | parts => " + ".intercalate parts

def Fact.source : Fact → String
  | .linear right r v => s!"read {if right then "r" else "l"}.regs {reg r} = {v.source "k"}"
  | .same a b => s!"read l.regs {reg a} = read r.regs {reg b}"

/-- The condition on the registers at the start, as a hypothesis about `s`. -/
def condSource : Cond → String
  | .eq r v => s!"read s.regs {reg r} = {num v}"
  | .below r v => s!"(read s.regs {reg r}).toNat < {v.toNat}"
  | .multipleOf r n => s!"(read s.regs {reg r}).toNat % {n} = 0"
  | .signed r bits =>
    let value := s!"(read s.regs {reg r}).toInt"
    s!"-{2 ^ (bits - 1)} ≤ {value} ∧ {value} < {2 ^ (bits - 1)}"
  | c@(.apart ..) => s!"({Challenge.cond c} : Cond).Holds s.regs"

/-- "Everything else is as at the start" for one side. -/
private def frame (side : String) (written : List Reg) : String :=
  "(∀ x : Reg, " ++ String.join (written.map fun r => s!"x ≠ {reg r} → ") ++ s!"read {side}.regs x = read s.regs x)"

/-- The goal of instruction `i` in round number `round` of a step. -/
private def goalName (side : String) (i round : Nat) : String :=
  if round = 0 then s!"{side}{i}" else s!"{side}{i}_{round}"

/--
The steps along a path, gone this many times, as a term of `Reaches`, or of `Returns` if the path ends with `ret`.
-/
private def chain (code : List Encoded) (side : String) (path : Path) (times : Nat := 1) : String :=
  let one (round i : Nat) (way : Way) : String :=
    let name := s!"{side}{i}"
    let goal := goalName side i round
    match code[i]?.bind Encoded.decode, way with
    | some .ret, _ => s!".ret (step_ret {name})"
    | some (.branch ..), .taken => s!".step (step_taken {name} ?{goal} (by rfl))"
    | some (.branch ..), _ => s!".step (step_not_taken {name} ?{goal})"
    | some (.jump _), _ => s!".step (step_jump {name} (by rfl))"
    | some (.load ..), _ => s!".step (step_load {name} ?{goal})"
    | some (.store ..), _ => s!".step (step_store {name} ?{goal})"
    | some (.reg ..), _ => s!".step (step_reg {name})"
    | some (.lui ..), _ => s!".step (step_lui {name})"
    | _, _ => s!".step (step_imm {name})"
  let steps := (List.range times).flatMap fun round => path.map fun (i, way) => one round i way
  let ends := path.getLast?.any fun (i, _) => code[i]?.bind Encoded.decode == some .ret
  let steps := if ends then steps else steps ++ [".refl"]
  -- four steps to a line
  let lines := (List.range ((steps.length + 3) / 4)).map fun j => " <| ".intercalate (steps.drop (4 * j) |>.take 4)
  " <|\n      ".intercalate lines

/-- The goals of a path that need a proof: branches, loads and stores. -/
private def goals (code : List Encoded) (side : String) (path : Path) (times : Nat := 1) : List String :=
  (List.range times).flatMap fun round => path.filterMap fun (i, _) => match code[i]?.bind Encoded.decode with
    | some (.branch ..) | some (.load ..) | some (.store ..) => some (goalName side i round)
    | _ => none

/-- The proof as Lean source, and for each fact the lines (counted in `lemmas` from 0) whose goals need it. -/
structure Written where
  draft : Draft
  lines : List (Fact × List Nat)

/-- The memory parts of the statement, and their names. -/
private def memoryParts (st : Statement) : List (String × String) :=
  if st.sameMemory then [("lm", "l.mem = r.mem")] else [("lm", "l.mem = s.mem"), ("rm", "r.mem = s.mem")]

/--
Writes the proof for loops of these shapes, connected by this statement. Nothing in it depends on more than the
claim, the shapes, the statement and `start`, an input that the claim allows.
-/
def Statement.draft (st : Statement) (c : Claim) (start : Input) (left right : Shape) : Written := Id.run do
  let conds := c.assume.zipIdx
  let hyps := String.join (conds.map fun (cond, i) => s!" (c{i} : {condSource cond})")
  let condArgs := String.join (conds.map fun (_, i) => s!" c{i}")
  let mem := memoryParts st
  let factNames := st.facts.zipIdx.map fun (_, i) => s!"f{i}"
  let pattern := "⟨" ++ ", ".intercalate (["k", "count"] ++ mem.map (·.1) ++ factNames ++ ["lo", "ro"]) ++ "⟩"
  let partCount := 1 + mem.length + st.facts.length + 2
  let mut out : Array String := #[]
  let mut lines : List (Fact × List Nat) := st.facts.map (·, [])
  let note (f : Nat) (lines : List (Fact × List Nat)) (line : Nat) :=
    lines.modify f fun (fact, ls) => (fact, ls ++ [line])
  out := out.push "open Matchmark.Prove"
  out := out.push "set_option linter.unusedVariables false"
  out := out.push ""
  out := out.push "/-- Closes a goal about the registers and memory after known steps. -/"
  out := out.push "macro \"by_steps\" : tactic => `(tactic| (simp [*, read_write, read_zero, Op.eval, Branch.eval,"
  out := out.push "  Load.size, Load.extend, Store.size, shift_mul, allowed, claim, Claim.parts, Part.region, Region.Has,"
  out := out.push "  BitVec.ult, BitVec.slt] <;> bv_omega))"
  out := out.push ""
  let decodeFacts (code : List Encoded) (side name : String) (shape : Shape) := Id.run do
    let indices := ((shape.before ++ shape.round ++ shape.finish).map (·.1)).eraseDups.mergeSort (· ≤ ·)
    indices.filterMap fun i => (code[i]?.bind Encoded.decode).map fun x =>
      s!"theorem {side}{i} : claim.{name}[{i}]?.bind Encoded.decode = some {instrSource x} := by rfl"
  out := out ++ (decodeFacts c.left "l" "left" left).toArray ++ (decodeFacts c.right "r" "right" right).toArray
  out := out.push ""
  let steps := s!"(read s.regs {reg st.rounds}).toNat" ++ if st.shift = 0 then "" else s!" / {2 ^ st.shift}"
  out := out.push s!"/-- What holds at the start of both loops when `n` steps are left: `k` steps are done, each {st.leftRounds} of"
  out := out.push s!"the left loop's rounds and {st.rightRounds} of the right one's. -/"
  out := out.push "def Holds (s : State) (n : Nat) (l r : State) : Prop :="
  let count := if st.shift = 0 then "k.toNat + n" else s!"{2 ^ st.shift} * (k.toNat + n)"
  out := out.push s!"  ∃ k : Word, {count} = (read s.regs {reg st.rounds}).toNat ∧"
  for (_, text) in mem do out := out.push s!"    {text} ∧"
  for f in st.facts do out := out.push s!"    {f.source} ∧"
  out := out.push s!"    {frame "l" st.leftWritten} ∧"
  out := out.push s!"    {frame "r" st.rightWritten}"
  out := out.push ""
  let reaches (side : String) (from' head : Nat) (s s' : String) :=
    s!"Reaches claim.{side} (claim.parts s.regs) {from'} {s} {head} {s'}"
  let cases (names : List String) := names.map fun name => s!"  case {name} => by_steps"
  -- a bullet for each part of `Holds`, with the lines of the facts noted
  let bullets (out : Array String) (lines : List (Fact × List Nat)) (indent : String) :=
    Id.run do
    let mut out := out
    let mut lines := lines
    for j in [:partCount] do
      let isFrame := j ≥ partCount - 2
      let written := if j = partCount - 2 then st.leftWritten else st.rightWritten
      let intro := if isFrame then s!"intro x{String.join (written.map fun _ => " _")}; " else ""
      let f := j - 1 - mem.length
      if j > mem.length && f < st.facts.length then lines := note f lines out.size
      out := out.push s!"{indent}· {intro}by_steps"
    return (out, lines)
  -- start
  out := out.push s!"theorem start (s : State){hyps} :"
  out := out.push s!"    ∃ l r, {reaches "left" 0 left.head "s" "l"} ∧"
  out := out.push s!"      {reaches "right" 0 right.head "s" "r"} ∧ Holds s ({steps}) l r := by"
  out := out.push "  refine ⟨_, _,"
  out := out.push s!"    {chain c.left "l" left.before},"
  out := out.push s!"    {chain c.right "r" right.before},"
  out := out.push s!"    0#32{String.join ((List.range partCount).map fun _ => ", ?_")}⟩"
  out := out ++ (cases (goals c.left "l" left.before ++ goals c.right "r" right.before)).toArray
  (out, lines) := bullets out lines "  "
  out := out.push ""
  -- round
  out := out.push s!"theorem round (s : State){hyps} (n : Nat) (l r : State) (h : Holds s (n + 1) l r) :"
  out := out.push s!"    ∃ l' r', {reaches "left" left.head left.head "l" "l'"} ∧"
  out := out.push s!"      {reaches "right" right.head right.head "r" "r'"} ∧ Holds s n l' r' := by"
  out := out.push s!"  obtain {pattern} := h"
  out := out.push "  refine ⟨_, _,"
  out := out.push s!"    {chain c.left "l" left.round st.leftRounds},"
  out := out.push s!"    {chain c.right "r" right.round st.rightRounds}, ?_⟩"
  out := out ++ (cases (goals c.left "l" left.round st.leftRounds ++ goals c.right "r" right.round st.rightRounds)).toArray
  out := out.push s!"  refine ⟨k + 1{String.join ((List.range partCount).map fun _ => ", ?_")}⟩"
  (out, lines) := bullets out lines "  "
  out := out.push ""
  -- finish
  let indices (shape : Shape) := (shape.before ++ shape.round ++ shape.finish).map (·.1)
  let compared := (writtenOn c.left (indices left) ++ writtenOn c.right (indices right)).eraseDups.filter (· ∉ c.mayDiffer)
  out := out.push s!"theorem finish (s : State){hyps} (l r : State) (h : Holds s 0 l r) :"
  out := out.push s!"    ∃ a b, Returns claim.left (claim.parts s.regs) a {left.head} l ∧"
  out := out.push s!"      Returns claim.right (claim.parts s.regs) b {right.head} r ∧ claim.Agree s.regs a b := by"
  out := out.push s!"  obtain {pattern} := h"
  let done := if st.shift = 0 then s!"k = read s.regs {reg st.rounds}"
    else s!"read s.regs {reg st.rounds} = {2 ^ st.shift}#32 * k"
  out := out.push s!"  have done : {done} := by bv_omega"
  out := out.push "  refine ⟨_, _,"
  out := out.push s!"    {chain c.left "l" left.finish},"
  out := out.push s!"    {chain c.right "r" right.finish}, ?_, ?_, ?_⟩"
  out := out ++ (cases (goals c.left "l" left.finish ++ goals c.right "r" right.finish)).toArray
  out := out.push "  · by_steps"
  out := out.push "  · intro x hx"
  out := out.push "    simp only [claim, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx"
  for r in compared do
    out := out.push s!"    by_cases h{r.toNat} : x = {reg r}"
    out := out.push s!"    · subst h{r.toNat}; by_steps"
  out := out.push "    by_steps"
  out := out.push "  · intro address _; by_steps"
  let haves := conds.map fun (cond, i) =>
    s!"    have c{i} : {condSource cond} := allows.1 ({Challenge.cond cond}) (by simp [claim])\n"
  let proof :=
    s!"  refine ⟨⟨{start.source}, by decide +kernel⟩, ?_⟩\n" ++
    "  · intro s allows\n" ++ String.join haves ++
    s!"    obtain ⟨l, r, toLeft, toRight, holds⟩ := start s{condArgs}\n" ++
    "    obtain ⟨a, b, ha, hb, agree⟩ :=\n" ++
    s!"      Returns.together (Holds s) (claim.Agree s.regs) (round s{condArgs}) (finish s{condArgs}) _ l r holds\n" ++
    "    exact ⟨a, b, Returns.of_reaches toLeft ha, Returns.of_reaches toRight hb, agree⟩"
  return { draft := { verdict := .equivalent, imports := ["Matchmark.Prove.Loops", "Matchmark.Prove.Run"],
                      lemmas := "\n".intercalate out.toList ++ "\n", proof }
           lines }

/-! ## The search -/

/-- How the search for loops in step ended. -/
inductive Outcome
  | proved (exported : FilePath)
  /-- the code does not have the form that is covered, and why -/
  | notCovered (reason : String)
  | failed (reason : String)

/-- The lines of Lean's output that name an error in `Solution.lean`, counted from 1. -/
def errorLines (output : String) : List Nat :=
  (output.splitOn "\n").filterMap fun line =>
    match line.splitOn ":" with
    | file :: number :: _ :: kind :: _ =>
      if file.endsWith "Solution.lean" && kind.trimAscii.toString == "error" then number.toNat? else none
    | _ => none

/-- The shapes of both sides, or why they are not covered. -/
def shapes (c : Claim) : Except String (Shape × Shape) := do
  let left ← (Shape.of c.left).mapError (s!"the left code is not covered: " ++ ·)
  let right ← (Shape.of c.right).mapError (s!"the right code is not covered: " ++ ·)
  return (left, right)

/--
Looks for a proof for about this long at most. A part of the statement that Lean cannot prove for the start or for a
round is dropped, and the proof is tried again.
-/
def prove (w : Workshop) (seconds : Nat) : IO Outcome := do
  let c := w.claim
  let (left, right) ← match shapes c with
    | .ok s => pure s
    | .error reason => return .notCovered reason
  let some start := MemoryDifferent.allowed c | return .failed "Loops in step: the search found no input that counts."
  let mut st ← match Statement.find c left.loop right.loop with
    | .ok st => pure st
    | .error reason => return .failed s!"Loops in step: {reason}."
  if st.words.isSome then
    return .failed "Loops in step: the sums on the way are not equal, and only the SAT solver connects those."
  let deadline := (← IO.monoMsNow) + 1000 * seconds
  let mut last := ""
  for _ in [:4] do
    let now ← IO.monoMsNow
    if deadline ≤ now then break
    let written := st.draft c start left right
    match ← w.try written.draft ((deadline - now) / 1000 + 1) with
    | .ok exported => return .proved exported
    | .error output =>
      last := ((output.splitOn "\n").find? (·.contains "error")).getD output
      -- the lines of `lemmas` begin after the imports and the claim
      let before := ((String.join (written.draft.imports.map fun m => s!"import {m}\n") ++
        w.header).splitOn "\n").length - 1
      let wrong := errorLines output |>.map (· - 1 - before)
      let failing := written.lines.filterMap fun (f, ls) => if ls.any (· ∈ wrong) then some f else none
      if failing.isEmpty then break
      st := { st with facts := st.facts.filter (· ∉ failing) }
  return .failed s!"Loops in step: Lean did not accept the proof from the connecting statement: {last}"

end Matchmark.Prove.InStep
