/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Lookup

/-!
# Following code along all its ways

`Paths.follow` goes through one piece of code, with its branches and jumps, and collects the clauses
about every number on the way. It keeps a list of open places and always goes on at the first one, in the order
of the indices or in another one that it is given. So the two ways of an `if` meet before the code behind them
is looked at, and a loop is unrolled round by round. [`Turns.lean`](Turns.lean) says when that needs another
order, and [`Apart.lean`](Apart.lean) when two ways that meet must not become one, and when the result of a
calculation, 0 or 1, needs two ways.

What comes behind a loop has to wait until no run can be in the loop any more. Where the number of rounds
depends on the input, that is a question for the solver. So `Paths.along` can give a place up after a number
of rounds. Its guard stays on the list, and whoever uses the result has to show that it is never true.

`Paths.along_fits` says: for every input there are numbers for the new rows with which all clauses are
true, and the run is at one of the places on the list.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The instructions of the code, each by its index. -/
def lines (code : List Encoded) : Index (Encoded × Nat) := .ofList 8 code

/--
A part of the code, by the turns of its instructions, in which places stay apart as long as a register or a cell of
memory has different numbers. The one with the smallest number goes on first.
-/
structure Apart where
  first : Nat
  last : Nat
  /-- the register, or the number of the cell -/
  reg : Nat
  /-- The one with the largest number goes on first. -/
  down : Bool := false
  deriving DecidableEq, Repr

/-- The order in which the open places go on, and what makes two places of one. -/
structure Order where
  /-- when each instruction has its turn -/
  turns : Index (Nat × Nat)
  apart : List Apart
  /-- the instructions behind which a place becomes two, one with the result 0 and one with the result 1 -/
  split : List Nat

/--
For the order in such a part: a number that grows with the constant in the register, and is another one for each first
value that the constant is added to. It is zero if the register is not a first value plus a constant.
-/
def Apart.number (a : Apart) (sums : Index Summed) (row : Rows) : Nat :=
  match Total.origin sums (row a.reg) with
  | (base, plus) =>
    bif Nat.ble base 31 then
      -- so a constant below zero comes before all others
      (bif a.down then 6442450943 - plus.toNat else plus.toNat + 2147483648) % 4294967296 * 32 + base + 1
    else 0

/-- `turn`, which is that of the instruction, behind a number for each of these parts of the code. -/
def turnIn (sums : Index Summed) (row : Rows) (turn : Nat) : List Apart → Nat → Nat
  | [], before => before * 4294967296 + turn
  | a :: rest, before =>
    turnIn sums row turn rest <|
      bif Nat.ble a.first turn && Nat.ble turn a.last then
        (before * 4294967296 + a.first) * 281474976710656 + a.number sums row
      else (before * 4294967296 + turn) * 281474976710656

/-- When a place has its turn. Without an order of its own, the code has that of the indices. -/
def turn (order : Option Order) (sums : Index Summed) (index : Nat) (row : Rows) : Nat :=
  match order with
  | none => index
  | some order => turnIn sums row ((order.turns.find index).getD index) order.apart 0

/-- Whether two open places become one: they have the same instruction and the same turn. -/
def Place.meets (p q : Place) : Bool := Nat.beq q.turn p.turn && Nat.beq q.index p.index

/-- Puts a place into a list that is in the order of the turns. If there is one that it meets, that one goes away. -/
def put (p : Place) : List Place → List Place
  | [] => [p]
  | q :: rest =>
    bif p.meets q then p :: rest
    else bif Nat.ble q.turn p.turn then q :: put p rest
    else p :: q :: rest

/-- The open place that `p` meets. -/
def Paths.meeting (s : Paths) (p : Place) : Option Place := s.places.find? p.meets

/--
One more place is open. If it meets another one, the two become one. A place has `width` rows, for the registers and
the cells.
-/
def Paths.opened (s : Paths) (width : Nat) (p : Place) : Paths :=
  match s.meeting p with
  | none => { s with places := put p s.places }
  | some q =>
    let (c, guard, s) := s.either q.guard p.guard
    let (rows, s) := s.chooseAll c q.row p.row (List.range width)
    { s with places := put { index := p.index, turn := p.turn, guard, row := .of rows } s.places }

/-- The run may be at `p` now, which gets its turn. -/
def Paths.arrive (s : Paths) (order : Option Order) (width : Nat) (p : Place) : Paths :=
  s.opened width { p with turn := turn order s.sums p.index p.row }

/-- Whether the branch is taken, if that is the same in every run. -/
def Paths.decided (s : Paths) (p : Place) (c : Branch) (a b : Reg) : Option Bool :=
  let x := p.row a.toNat
  let y := p.row b.toNat
  if x = y then some (c.eval 0#32 0#32) else
  match Total.ofRow s.sums x, Total.ofRow s.sums y with
  | some v, some w => Total.decides c v w
  | _, _ => none

/--
Two rows that hold the same if and only if the rows `x` and `y` do. They are others if a row and a constant are all that
the sums in `x` and `y` do not share. So `p + i` against `p + n` is `i` against `n`, for a pointer `p` as for a number.
-/
def Paths.sides (s : Paths) (row : Rows) (x y : Nat) : Nat × Nat × Paths :=
  let found := (Total.ofRow s.sums x).bind fun a => (Total.ofRow s.sums y).bind fun b =>
    (Total.meet a b).or (Total.meet b a)
  match found with
  | some (z, value) =>
    -- a register, only to have a row with this number
    let t := (s.state row).take 31#5 s.next (s.next + 1) (.number value)
    (z, t.row 31, s.having t)
  | none => (x, y, s)

/-- A literal that says whether the branch is taken, and the state with the rows that it needs. -/
def Paths.condition (s : Paths) (p : Place) (c : Branch) (a b : Reg) : Option (Lit × Paths) :=
  let x := p.row a.toNat
  let y := p.row b.toNat
  -- a comparison whose result goes to `x0`
  let below (op : Op) (value : Bool) :=
    match step (s.state p.row) (.reg op 0#5 a b) with
    | none => none
    | some t => (t.calculated op x y).map fun z => (⟨z, 0, value⟩, s.having t)
  match c with
  | .eq =>
    let (x, y, s) := s.sides p.row x y
    some (s.equal x y)
  | .ne =>
    let (x, y, s) := s.sides p.row x y
    let (same, s) := s.equal x y
    some (same.flip, s)
  | .lt => below .slt true
  | .ge => below .slt false
  | .ltu => below .sltu true
  | .geu => below .sltu false

/-- The run may be at `yes` now if `c` is true, and at `no` if it is false. -/
def Paths.fork (s : Paths) (order : Option Order) (width : Nat) (c : Lit) (yes no : Place) : Paths :=
  let (notTaken, s) := s.both no.guard c.flip
  let (taken, s) := s.both yes.guard c
  (s.arrive order width { no with guard := notTaken }).arrive order width { yes with guard := taken }

/-- The register that the instruction sets to 0 or 1, if the instruction alone says so. -/
def bit? : Instr → Option Reg
  | .reg .slt rd _ _ | .reg .sltu rd _ _ | .imm .slt rd _ _ | .imm .sltu rd _ _ => real rd
  | .imm .and rd _ value => if value = 1#32 then real rd else none
  | .imm .srl rd _ value => if value = 31#32 then real rd else none
  | _ => none
where
  /-- `x0` stays zero -/
  real (rd : Reg) : Option Reg := if rd = 0#5 then none else some rd

/-- The register that is 0 or 1 behind this instruction, if a place becomes two there. -/
def splitAt (order : Option Order) (index : Nat) (i : Instr) : Option Reg :=
  match order with
  | none => none
  | some order => bif order.split.any (Nat.beq index) then bit? i else none

/--
The run may be at `p` now, with 0 or 1 in register `rd`. If it is not known which one, the place becomes two as at a
branch, and the register has a number that is known at both.
-/
def Paths.split (s : Paths) (order : Option Order) (width : Nat) (p : Place) (rd : Reg) : Paths :=
  if (s.decided p .ne rd 0#5).isSome then s.arrive order width p else
  let zero := (s.state p.row).take rd s.next (s.next + 1) (.number 0#32)
  let s := s.having zero
  let one := (s.state p.row).take rd s.next (s.next + 1) (.number 1#32)
  (s.having one).fork order width ⟨p.row rd.toNat, 0, true⟩ { p with row := one.row } { p with row := zero.row }

/-- An index that no run gets to, behind the one for a run that has returned. -/
def nowhere (code : List Encoded) : Nat := code.length + 1

/-- The run may be at `p`, and does not go on there. The place moves to `nowhere`, behind all others. -/
def Paths.leave (s : Paths) (code : List Encoded) (order : Option Order) (p : Place) : Paths :=
  let index := nowhere code
  { s with places := s.places ++ [{ p with index, turn := turn order s.sums index p.row }] }

/-- Where a branch goes on if it is taken, and if it is not. A way out of the code leads to `nowhere`. -/
def forks (code : List Encoded) (index : Nat) (offset : Word) : Nat × Nat :=
  ((target code index offset).getD (nowhere code), if index + 1 < code.length then index + 1 else nowhere code)

/--
Does one instruction, at the first of the open places. A `ret` leads to a place behind the last
instruction. `none` means that a proof does not cover the instruction, or that every run leaves the code there. A run
that leaves the code at a branch never returns, so that place is at `nowhere`. So is one that is not in the table of a
load or store. `at'` are the `lines` of the code, and `layout` has the cells of memory that it may use.
-/
def Paths.step (code : List Encoded) (at' : Index (Encoded × Nat)) (layout : Layout) (order : Option Order)
    (s : Paths) : Option Paths :=
  match s.places with
  | [] => none
  | p :: rest =>
    let s := { s with places := rest }
    match (at'.find p.index).bind Encoded.decode with
    | none => none
    | some .ret => some (s.arrive order layout.width { p with index := code.length })
    | some (.jump offset) =>
      (target code p.index offset).map fun index => s.arrive order layout.width { p with index }
    | some (.branch c a b offset) =>
      match forks code p.index offset with
      | (yes, no) =>
        match s.decided p c a b with
        | some taken => some (s.arrive order layout.width { p with index := if taken then yes else no })
        | none =>
          (s.condition p c a b).map fun (taken, s) =>
            s.fork order layout.width taken { p with index := yes } { p with index := no }
    | some i =>
      if p.index + 1 < code.length then
        match s.access layout p i with
        | some (row, s) => some (s.arrive order layout.width { p with index := p.index + 1, row })
        | none =>
          match Sat.step (s.state p.row) i with
          | some t =>
            let next := { p with index := p.index + 1, row := t.row }
            match splitAt order p.index i with
            | none => some ((s.having t).arrive order layout.width next)
            | some rd => some ((s.having t).split order layout.width next rd)
          | none =>
            (s.lookup layout p i).map fun (hit, row, s) =>
              match hit with
              | none => s.arrive order layout.width { p with index := p.index + 1, row }
              | some hit =>
                let (there, s) := s.both p.guard hit
                let (miss, s) := s.both p.guard hit.flip
                (s.leave code order { p with guard := miss }).arrive order layout.width
                  { p with index := p.index + 1, guard := there, row }
      else none

/-- `go s`, with the tables worked out first. A table can stay the same for many steps, and each step reads it. -/
def Paths.ready {α : Type} (s : Paths) (go : Paths → α) : α :=
  s.results.ready fun results =>
  s.sums.ready fun sums =>
  s.facts.ready fun facts => go { s with results, sums, facts }

theorem Paths.ready_eq {α : Type} (s : Paths) (go : Paths → α) : s.ready go = go s := by
  simp only [Paths.ready, Index.ready_eq]

/-- Goes on until the first open place is not in the code, for at most `limit` steps. -/
def Paths.follow (code : List Encoded) (at' : Index (Encoded × Nat)) (layout : Layout) (order : Option Order) :
    Nat → Paths → Option Paths
  | 0, s => some s
  | limit + 1, s =>
    match s.places with
    | [] => none
    | p :: _ =>
      if code.length ≤ p.index then some s
      else
        match s.step code at' layout order with
        | none => none
        | some s => s.ready (follow code at' layout order limit)

/--
Gives up the first of the open places, if it is in the code. It moves to `nowhere`, behind all others. So nothing
happens to it any more, and its guard is still on the list.
-/
def Paths.giveUp (code : List Encoded) (order : Option Order) (s : Paths) : Paths :=
  match s.places with
  | [] => s
  | p :: rest =>
    if p.index < code.length then
      Paths.leave { s with places := rest } code order p
    else s

/--
Follows the code by a plan. Each number says how many steps to take until the first open place is given up. At
the end nothing is left to give up, so code that only goes forward needs a single number.
-/
def Paths.along (code : List Encoded) (at' : Index (Encoded × Nat)) (layout : Layout) (order : Option Order) :
    List Nat → Paths → Option Paths
  | [], s => some s
  | limit :: plan, s =>
    match s.follow code at' layout order limit with
    | none => none
    | some s => along code at' layout order plan (s.giveUp code order)

/--
The start: one place, at the first instruction, with everything in the rows of `t`. Its guard is always
true, because `x0` is zero. The `facts` are about rows that are there already. Without `turns`, the instructions
have their turns in the order of the indices.
-/
def Paths.start (code : List Encoded) (t : State) (facts : Index Fact) : Option Paths :=
  if code.isEmpty then none else some {
    places := [{ index := 0, guard := ⟨t.row 0, 0, false⟩, row := t.row }]
    next := t.next
    families := t.families
    known := t.known
    results := t.results
    sums := t.sums
    facts }

/-! ## What is true for one input -/

/--
The run of the code from the state `start` gets to instruction `index` in the state `now`: what it ends with
from there, it ends with from the start. Behind the last instruction it has returned. The code may use these
parts of memory. It has changed nothing but the cells, which are at these addresses and have these sizes.
-/
structure Gets (code : List Encoded) (parts : List Region) (cells : List (Word × Nat)) (start : RV32.State)
    (index : Nat) (now : RV32.State) : Prop where
  run : if index = code.length then
      Returns code parts ⟨read now.regs 1#5 &&& 0xfffffffe#32, now.regs, now.mem⟩ 0 start
    else ∀ e, Returns code parts e index now → Returns code parts e 0 start
  rest : ∀ address, (∀ cell ∈ cells, cell.2 ≤ (address - cell.1).toNat) → now.mem address = start.mem address

/-- What the rows are about when this code is followed from the state `start`. -/
def Course.of (code : List Encoded) (parts : List Region) (cells : List (Word × Nat)) (start : RV32.State) :
    Course :=
  ⟨cells, Gets code parts cells start⟩

section Gets

variable {code : List Encoded} {parts : List Region} {cells : List (Word × Nat)} {start now now' : RV32.State}
  {index index' : Nat}

/-- One step further. -/
theorem Gets.at (h : Gets code parts cells start index now) (hi : index < code.length)
    (hi' : index' < code.length) (hs : RV32.step code parts index now = some (.at index' now'))
    (rest : ∀ address, (∀ cell ∈ cells, cell.2 ≤ (address - cell.1).toNat) →
      now'.mem address = now.mem address) :
    Gets code parts cells start index' now' := by
  refine ⟨?_, fun address ha => (rest address ha).trans (h.rest address ha)⟩
  have run := h.run
  rw [ite_eq_right (by omega)] at run ⊢
  exact fun e he => run e (.step hs he)

/-- A return leads behind the last instruction. -/
theorem Gets.exit (h : Gets code parts cells start index now) (hi : index < code.length)
    (hs : RV32.step code parts index now =
      some (.exit ⟨read now.regs 1#5 &&& 0xfffffffe#32, now.regs, now.mem⟩)) :
    Gets code parts cells start code.length now := by
  refine ⟨?_, h.rest⟩
  have run := h.run
  rw [ite_eq_right (by omega)] at run
  rw [ite_eq_left rfl]
  exact run _ (.ret hs)

/-- Nothing happens behind the place where a run returns. -/
theorem Gets.nowhere (h : Gets code parts cells start index now) :
    Gets code parts cells start (Sat.nowhere code) now := by
  refine ⟨?_, h.rest⟩
  unfold Sat.nowhere
  rw [ite_eq_right (by omega)]
  intro e h
  cases h <;> rename_i hs <;> simp [RV32.step] at hs

end Gets

/--
What a course has to keep true when the code goes on, for the lemmas below: one step from a place to the next,
a return to the place behind the last instruction, and a move to `nowhere`. A step changes nothing in memory but
the cells.
-/
structure Course.Follows (code : List Encoded) (parts : List Region) (course : Course) : Prop where
  step : ∀ {index index' : Nat} {now now' : RV32.State}, course.Here index now → index < code.length →
    index' < code.length → RV32.step code parts index now = some (.at index' now') →
    (∀ address, (∀ cell ∈ course.cells, cell.2 ≤ (address - cell.1).toNat) →
      now'.mem address = now.mem address) → course.Here index' now'
  exit : ∀ {index : Nat} {now : RV32.State}, course.Here index now → index < code.length →
    RV32.step code parts index now = some (.exit ⟨read now.regs 1#5 &&& 0xfffffffe#32, now.regs, now.mem⟩) →
    course.Here code.length now
  nowhere : ∀ {index : Nat} {now : RV32.State}, course.Here index now → course.Here (Sat.nowhere code) now

theorem Course.of_follows {code : List Encoded} {parts : List Region} {cells : List (Word × Nat)}
    {start : RV32.State} : (Course.of code parts cells start).Follows code parts :=
  ⟨Gets.at, Gets.exit, Gets.nowhere⟩

/-! ### Putting a place into the list -/

/-- Two places that meet have the same instruction. -/
theorem Place.index_eq_of_meets {p q : Place} (h : p.meets q = true) : q.index = p.index :=
  Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h).2

theorem mem_put {p q : Place} {ps : List Place} (h : q ∈ put p ps) : q = p ∨ q ∈ ps := by
  induction ps with
  | nil => exact .inl (List.mem_singleton.1 h)
  | cons a rest ih =>
    unfold put at h
    cases hm : p.meets a with
    | true =>
      rw [hm, Bool.cond_true] at h
      exact (List.mem_cons.1 h).imp id (.tail _)
    | false =>
      rw [hm, Bool.cond_false] at h
      cases hl : Nat.ble a.turn p.turn with
      | true =>
        rw [hl, Bool.cond_true] at h
        rcases List.mem_cons.1 h with h | h
        · exact .inr (h ▸ .head _)
        · exact (ih h).imp id (.tail _)
      | false =>
        rw [hl, Bool.cond_false] at h
        exact List.mem_cons.1 h

theorem mem_put_self (p : Place) (ps : List Place) : p ∈ put p ps := by
  induction ps with
  | nil => exact .head _
  | cons a rest ih =>
    unfold put
    cases p.meets a with
    | true => exact .head _
    | false =>
      cases Nat.ble a.turn p.turn with
      | true => exact .tail _ ih
      | false => exact .head _

/-- An old place is still there, or it is the one that `p` meets. -/
theorem put_keeps {p q : Place} {ps : List Place} (h : q ∈ ps) :
    q ∈ put p ps ∨ ps.find? p.meets = some q := by
  induction ps with
  | nil => cases h
  | cons a rest ih =>
    unfold put
    cases hm : p.meets a with
    | true =>
      rcases List.mem_cons.1 h with rfl | h
      · exact .inr (List.find?_cons_of_pos hm)
      · exact .inl (.tail _ h)
    | false =>
      have found : (a :: rest).find? p.meets = rest.find? p.meets := by rw [List.find?_cons, hm]
      rw [found]
      cases Nat.ble a.turn p.turn with
      | true =>
        rcases List.mem_cons.1 h with rfl | h
        · exact .inl (.head _)
        · exact (ih h).imp (.tail _) id
      | false => exact .inl (.tail _ h)

/-! ### Every step keeps this true -/

variable {s : Paths} {p : Place} {vs : List Word} {course : Course} {here : Bool} {now : RV32.State}
  {width : Nat}

theorem Paths.Sound.put (sound : s.Sound vs course) (hp : p.Holds vs course here now) :
    Paths.Sound { s with places := put p s.places } vs course :=
  ⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
    fun q hq => by
    rcases mem_put hq with rfl | hq
    · exact ⟨_, _, hp⟩
    · exact sound.places q hq⟩

/-- The run is still at one of the places after `put`, or it was at the one that went away. -/
theorem Paths.Open.put (h : s.Open vs course) (p : Place) :
    Paths.Open { s with places := put p s.places } vs course ∨
      ∃ q now, s.meeting p = some q ∧ q.Holds vs course true now := by
  obtain ⟨q, hq, now, h⟩ := h
  exact (put_keeps hq).imp (fun hq => ⟨q, hq, now, h⟩) fun hq => ⟨q, now, hq, h⟩

theorem Paths.opened_holds (sound : s.Sound vs course) (hw : width = 32 + course.cells.length)
    (hp : p.Holds vs course here now) :
    ∃ vs', vs <+: vs' ∧ (s.opened width p).Sound vs' course ∧
      (here = true ∨ s.Open vs course → (s.opened width p).Open vs' course) := by
  unfold Paths.opened
  split
  · rename_i none
    refine ⟨vs, List.prefix_rfl, sound.put hp, ?_⟩
    rintro (rfl | h)
    · exact ⟨p, mem_put_self _ _, now, hp⟩
    · refine (h.put p).resolve_right ?_
      rintro ⟨q, _, hq, _⟩
      cases none.symm.trans hq
  · rename_i q meeting
    obtain ⟨there, now', hq⟩ := sound.places q (List.mem_of_find?_eq_some meeting)
    have same : q.index = p.index := Place.index_eq_of_meets (List.find?_some meeting)
    have h := either_holds sound hq.guard hp.guard
    split
    rename_i c guard s1 he
    rw [he] at h
    obtain ⟨vs1, le1, sound1, places1, hg, chosen, hc, choice⟩ := h
    have h := chooseAll_holds (regs := List.range width) (va := held course.cells now')
      (vb := held course.cells now) sound1 hc
      (fun i hi => (hq.row i (hw ▸ List.mem_range.1 hi)).mono le1)
      (fun i hi => (hp.row i (hw ▸ List.mem_range.1 hi)).mono le1)
    split
    rename_i rows s2 hrows
    rw [hrows] at h
    obtain ⟨vs2, le2, sound2, places2, hr⟩ := h
    have le := le1.trans le2
    have both : ({ index := p.index, turn := p.turn, guard, row := .of rows } : Place).Holds vs2 course
        (there || here) (if chosen then now' else now) := by
      refine ⟨fun h => ?_, hg.mono le2, fun i hi => ?_⟩
      · have := choice h
        cases chosen with
        | true => exact same ▸ hq.run this
        | false => exact hp.run this
      · have := hr i i (by simp [hw, hi])
        rw [Rows.of_apply]
        cases chosen <;> simpa using this
    refine ⟨vs2, le, sound2.put both, ?_⟩
    rintro (rfl | h)
    · exact ⟨_, mem_put_self _ _, _, by simpa using both⟩
    · refine ((h.mono le (places2.trans places1)).put _).elim id ?_
      rintro ⟨a, _, ha, h⟩
      -- the place that went away is `q`
      unfold Paths.meeting at ha meeting
      rw [show s2.places = s.places from places2.trans places1] at ha
      cases meeting.symm.trans ha
      cases (hq.guard.mono le).unique h.guard
      exact ⟨_, mem_put_self _ _, _, by simpa using both⟩

theorem Paths.arrive_holds {order : Option Order} (sound : s.Sound vs course)
    (hw : width = 32 + course.cells.length) (hp : p.Holds vs course here now) :
    ∃ vs', vs <+: vs' ∧ (s.arrive order width p).Sound vs' course ∧
      (here = true ∨ s.Open vs course → (s.arrive order width p).Open vs' course) :=
  opened_holds sound hw ⟨hp.run, hp.guard, hp.row⟩

theorem Paths.decided_holds {c : Branch} {a b : Reg} {taken : Bool} (sound : s.Sound vs course)
    (hp : p.Holds vs course here now) (h : s.decided p c a b = some taken) :
    taken = c.eval (read now.regs a) (read now.regs b) := by
  have fits := sound.state hp.reg (starts_getD vs)
  simp only [Paths.decided] at h
  split at h
  · rename_i same
    cases h
    have eq : read now.regs a = read now.regs b := by
      rw [← fits.row a, ← fits.row b]
      change vs.getD (p.row a.toNat) 0#32 = vs.getD (p.row b.toNat) 0#32
      rw [same]
    rw [eq]
    cases c <;> simp [Branch.eval, BitVec.slt, BitVec.ult]
  · split at h
    · rename_i v w hv hw
      have hv : vs.getD (p.row a.toNat) 0#32 = _ := Total.ofRow_holds fits.sums hv
      have hw : vs.getD (p.row b.toNat) 0#32 = _ := Total.ofRow_holds fits.sums hw
      rw [Total.decides_holds h, ← hv, ← hw]
      exact congr (congrArg c.eval (fits.row a)) (fits.row b)
    · cases h

theorem Paths.sides_holds {x y : Nat} {v w : Word} (sound : s.Sound vs course) (hp : p.Holds vs course here now)
    (hx : Puts vs x v) (hy : Puts vs y w) :
    ∃ vs' v' w', vs <+: vs' ∧ (s.sides p.row x y).2.2.Sound vs' course ∧
      (s.sides p.row x y).2.2.places = s.places ∧ Puts vs' (s.sides p.row x y).1 v' ∧
      Puts vs' (s.sides p.row x y).2.1 w' ∧ decide (v' = w') = decide (v = w) := by
  unfold Paths.sides
  simp only
  split
  · rename_i z value found
    let t := (s.state p.row).take 31#5 s.next (s.next + 1) (.number value)
    have ⟨sound1, fits⟩ := having_holds (t := t) (i := .lui 31#5 value) sound hp.reg rfl
    have le : vs <+: vs ++ [value] := List.prefix_append ..
    have hvalue : Puts (vs ++ [value]) (t.row 31) value := fun rows hr =>
      ((fits rows hr).row 31#5).trans (by simp [exec, RV32.read, RV32.write])
    have cancel (a b : Word) : a - b + value = value ↔ a = b := by
      rw [show (a - b + value = value) = (a - b + value = 0#32 + value) by rw [BitVec.zero_add], BitVec.add_left_inj,
        BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
    obtain ⟨a, ha, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨b, hb, found⟩ := Option.bind_eq_some_iff.1 found
    have total (rows : Nat → Word) (hr : Starts (vs ++ [value]) rows) :
        Total.value rows a = v ∧ Total.value rows b = w :=
      have sums := sound.sums rows (hr.of_prefix le)
      ⟨(Total.ofRow_holds sums ha).symm.trans (hx.mono le rows hr),
        (Total.ofRow_holds sums hb).symm.trans (hy.mono le rows hr)⟩
    rcases Option.or_eq_some_iff.1 found with found | ⟨-, found⟩
    · refine ⟨_, v - w + value, value, le, sound1, rfl, fun rows hr => ?_, hvalue, ?_⟩
      · rw [Total.meet_holds (rows := rows) found, (total rows hr).1, (total rows hr).2]
      · exact decide_eq_decide.2 (cancel v w)
    · refine ⟨_, w - v + value, value, le, sound1, rfl, fun rows hr => ?_, hvalue, ?_⟩
      · rw [Total.meet_holds (rows := rows) found, (total rows hr).1, (total rows hr).2]
      · exact decide_eq_decide.2 ((cancel w v).trans eq_comm)
  · exact ⟨vs, v, w, List.prefix_rfl, sound, rfl, hx, hy, rfl⟩

theorem Paths.condition_holds {s' : Paths} {c : Branch} {a b : Reg} {taken : Lit}
    (sound : s.Sound vs course) (hp : p.Holds vs course here now)
    (h : s.condition p c a b = some (taken, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      Settles vs' taken (c.eval (read now.regs a) (read now.regs b)) := by
  obtain ⟨vs0, v, w, le0, sound0, places0, hv, hw, same⟩ := sides_holds sound hp (hp.reg a) (hp.reg b)
  obtain ⟨vs1, le1, sound1, places1, equal⟩ := equal_holds sound0 hv hw
  rw [same] at equal
  -- the four that look which number is smaller
  have below (op : Op) (value : Bool)
      (hc : ∀ v, v = op.eval (read now.regs a) (read now.regs b) →
        (v.getLsbD 0 == value) = c.eval (read now.regs a) (read now.regs b))
      (h : (match Sat.step (s.state p.row) (.reg op 0#5 a b) with
        | none => none
        | some t => (t.calculated op (p.row a.toNat) (p.row b.toNat)).map fun z =>
            ((⟨z, 0, value⟩ : Lit), s.having t)) = some (taken, s')) :
      ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
        Settles vs' taken (c.eval (read now.regs a) (read now.regs b)) := by
    split at h
    · cases h
    · rename_i t ht
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨z, hz, h⟩ := h
      cases h
      have ⟨sound', fits⟩ := having_holds sound hp.reg ht
      have le : vs <+: vs ++ newRows now.regs (.reg op 0#5 a b) := List.prefix_append ..
      refine ⟨_, le, sound', rfl, by simp, fun rows hr => hc _ ?_⟩
      rw [(fits rows hr).calculated hz, (hp.reg a).mono le rows hr, (hp.reg b).mono le rows hr]
  unfold Paths.condition at h
  simp only at h
  cases c with
  | eq =>
    simp only [Option.some.injEq] at h
    rw [h] at sound1 places1 equal
    exact ⟨vs1, le0.trans le1, sound1, places1.trans places0, equal⟩
  | ne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨vs1, le0.trans le1, sound1, places1.trans places0, equal.flip⟩
  | lt =>
    refine below .slt true ?_ h
    rintro _ rfl
    cases hb : (read now.regs a).slt (read now.regs b) <;> simp [Op.eval, Branch.eval, hb]
  | ge =>
    refine below .slt false ?_ h
    rintro _ rfl
    cases hb : (read now.regs a).slt (read now.regs b) <;> simp [Op.eval, Branch.eval, hb]
  | ltu =>
    refine below .sltu true ?_ h
    rintro _ rfl
    cases hb : (read now.regs a).ult (read now.regs b) <;> simp [Op.eval, Branch.eval, hb]
  | geu =>
    refine below .sltu false ?_ h
    rintro _ rfl
    cases hb : (read now.regs a).ult (read now.regs b) <;> simp [Op.eval, Branch.eval, hb]

/--
The run goes on at the one place or at the other. The rows of both hold the numbers of some state, and that is the
state of the run at the place where it is.
-/
theorem Paths.fork_holds {order : Option Order} {c : Lit} {yes no : Place} {chosen : Bool}
    {nowYes nowNo : RV32.State} (sound : s.Sound vs course) (hw : width = 32 + course.cells.length)
    (hc : Settles vs c chosen) (guardYes : Settles vs yes.guard here) (guardNo : Settles vs no.guard here)
    (goYes : here = true → chosen = true → course.Here yes.index nowYes)
    (goNo : here = true → chosen = false → course.Here no.index nowNo)
    (rowYes : ∀ i < 32 + course.cells.length, Puts vs (yes.row i) (held course.cells nowYes i))
    (rowNo : ∀ i < 32 + course.cells.length, Puts vs (no.row i) (held course.cells nowNo i)) :
    ∃ vs', vs <+: vs' ∧ (s.fork order width c yes no).Sound vs' course ∧
      (here = true ∨ s.Open vs course → (s.fork order width c yes no).Open vs' course) := by
  obtain ⟨vs1, le1, sound1, places1, hno⟩ := both_holds sound guardNo hc.flip
  obtain ⟨vs2, le2, sound2, places2, hyes⟩ := both_holds sound1 (guardYes.mono le1) (hc.mono le1)
  have atNo : Place.Holds { no with guard := (s.both no.guard c.flip).1 } vs2 course (here && !chosen) nowNo := by
    refine ⟨fun h => ?_, hno.mono le2, fun i hi => (rowNo i hi).mono (le1.trans le2)⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact goNo h.1 h.2
  have atYes : Place.Holds { yes with guard := ((s.both no.guard c.flip).2.both yes.guard c).1 } vs2 course
      (here && chosen) nowYes := by
    refine ⟨fun h => ?_, hyes, fun i hi => (rowYes i hi).mono (le1.trans le2)⟩
    simp only [Bool.and_eq_true] at h
    exact goYes h.1 h.2
  obtain ⟨vs3, le3, sound3, open3⟩ := arrive_holds (order := order) sound2 hw atNo
  obtain ⟨vs4, le4, sound4, open4⟩ := arrive_holds (order := order) sound3 hw (atYes.mono le3)
  refine ⟨vs4, ((le1.trans le2).trans le3).trans le4, sound4, fun h => open4 ?_⟩
  rcases h with rfl | h
  · cases chosen with
    | true => exact .inl rfl
    | false => exact .inr (open3 (.inl rfl))
  · exact .inr (open3 (.inr (h.mono (le1.trans le2) (places2.trans places1))))

theorem bit_of_lt {v : Word} (h : v.toNat < 2) : ∃ b : Bool, v = bif b then 1#32 else 0#32 :=
  match hv : v.toNat, h with
  | 0, _ => ⟨false, BitVec.eq_of_toNat_eq hv⟩
  | 1, _ => ⟨true, BitVec.eq_of_toNat_eq hv⟩

theorem bit_eq (b : Bool) : ((bif b then 1#32 else 0#32 : Word).getLsbD 0 == true) = b := by
  cases b <;> decide

theorem bit_holds {i : Instr} {rd : Reg} (h : bit? i = some rd) (r : Regs) :
    rd ≠ 0#5 ∧ ∃ b : Bool, exec r i rd = bif b then 1#32 else 0#32 := by
  have real {d : Reg} (h : bit?.real d = some rd) : rd ≠ 0#5 ∧ rd = d := by
    unfold bit?.real at h
    split at h
    · cases h
    · cases h
      exact ⟨by assumption, rfl⟩
  unfold bit? at h
  split at h
  iterate 4
    obtain ⟨ne, rfl⟩ := real h
    exact ⟨ne, _, (ite_eq_left rfl).trans (Bool.cond_eq_ite ..).symm⟩
  · rename_i a value
    split at h
    · subst value
      obtain ⟨ne, rfl⟩ := real h
      have ⟨b, hb⟩ := bit_of_lt (v := RV32.read r a &&& 1#32) (Nat.lt_succ_of_le Nat.and_le_right)
      exact ⟨ne, b, (ite_eq_left rfl).trans hb⟩
    · cases h
  · rename_i a value
    split at h
    · subst value
      obtain ⟨ne, rfl⟩ := real h
      have ⟨b, hb⟩ := bit_of_lt (v := RV32.read r a >>> 31) (by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (RV32.read r a).isLt)
      exact ⟨ne, b, (ite_eq_left rfl).trans hb⟩
    · cases h
  · cases h

theorem bit_of_splitAt {order : Option Order} {index : Nat} {i : Instr} {rd : Reg}
    (h : splitAt order index i = some rd) : bit? i = some rd := by
  unfold splitAt at h
  split at h
  · cases h
  · rename_i order
    cases hs : order.split.any (Nat.beq index) with
    | true => rwa [hs, Bool.cond_true] at h
    | false =>
      rw [hs] at h
      cases h

theorem write_self {r : Regs} {rd : Reg} {v : Word} (h : r rd = v) : write r rd v = r := by
  funext i
  unfold write
  split
  · rename_i same
    rw [same, h]
  · rfl

/-- A register that is 0 or 1: the run goes on at the place that has its number. -/
theorem Paths.split_holds {order : Option Order} {rd : Reg} (sound : s.Sound vs course)
    (hw : width = 32 + course.cells.length) (hp : p.Holds vs course here now) (ne : rd ≠ 0#5)
    (bit : ∃ b : Bool, now.regs rd = bif b then 1#32 else 0#32) :
    ∃ vs', vs <+: vs' ∧ (s.split order width p rd).Sound vs' course ∧
      (here = true ∨ s.Open vs course → (s.split order width p rd).Open vs' course) := by
  unfold Paths.split
  split
  · exact arrive_holds sound hw hp
  obtain ⟨chosen, hb⟩ := bit
  let zero := (s.state p.row).take rd s.next (s.next + 1) (.number 0#32)
  let s1 := s.having zero
  let one := (s1.state p.row).take rd s1.next (s1.next + 1) (.number 1#32)
  have ⟨sound1, rowNo⟩ := having_rows (t := zero) (i := .lui rd 0#32) sound hp.row rfl
  have le1 : vs <+: vs ++ [0#32] := List.prefix_append ..
  have ⟨sound2, rowYes⟩ := having_rows (t := one) (i := .lui rd 1#32) sound1 (hp.mono le1).row rfl
  have le2 : vs <+: vs ++ [0#32] ++ [1#32] := le1.trans (List.prefix_append ..)
  have there := hp.mono le2
  have hc : Settles (vs ++ [0#32] ++ [1#32]) ⟨p.row rd.toNat, 0, true⟩ chosen := by
    refine ⟨Nat.zero_lt_succ _, fun rows hr => ?_⟩
    rw [Lit.eval, there.reg rd rows hr, RV32.read, ite_eq_right ne, hb]
    exact bit_eq chosen
  obtain ⟨vs3, le3, sound3, open3⟩ := fork_holds (order := order) (yes := { p with row := one.row })
    (no := { p with row := zero.row }) (nowYes := ⟨write now.regs rd 1#32, now.mem⟩)
    (nowNo := ⟨write now.regs rd 0#32, now.mem⟩) sound2 hw hc there.guard there.guard
    (fun h c => by
      rw [write_self (by rw [hb, c]; rfl)]
      exact hp.run h)
    (fun h c => by
      rw [write_self (by rw [hb, c]; rfl)]
      exact hp.run h)
    rowYes fun i hi => (rowNo i hi).mono (List.prefix_append ..)
  exact ⟨vs3, le2.trans le3, sound3, fun h => open3 (h.imp id fun h => h.mono le2 rfl)⟩

theorem startingAt_lt {code : List Encoded} {byte j : Nat} (h : startingAt code byte = some j) :
    j < code.length := by
  induction code generalizing byte j with
  | nil => simp [startingAt] at h
  | cons i rest ih =>
    unfold startingAt at h
    split at h
    · cases ‹_ :: _ = []›
    · cases h
      simp
    · rename_i heq _
      cases heq
      split at h
      · cases h
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ih hk
        simp only [List.length_cons]
        omega

theorem target_lt {code : List Encoded} {index j : Nat} {offset : Word}
    (h : target code index offset = some j) : j < code.length := by
  unfold target at h
  simp only at h
  split at h
  · exact startingAt_lt h
  · cases h

/-! ### Following the code -/

variable {code : List Encoded} {parts : List Region} {cells : List (Word × Nat)} {start : RV32.State}
  {layout : Layout}

theorem Paths.leave_holds {order : Option Order} (follows : course.Follows code parts) (sound : s.Sound vs course)
    (hp : p.Holds vs course here now) :
    (s.leave code order p).Sound vs course ∧
      (here = true ∨ s.Open vs course →
        (s.leave code order p).Open vs course) := by
  have moved : Place.Holds { p with index := nowhere code, turn := turn order s.sums (nowhere code) p.row } vs
      course here now := ⟨fun h => follows.nowhere (hp.run h), hp.guard, hp.row⟩
  refine ⟨⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts, fun q hq => ?_⟩, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact sound.places q hq
    · cases List.mem_singleton.1 hq
      exact ⟨here, now, moved⟩
  · rintro (rfl | ⟨q, hq, now', there⟩)
    · exact ⟨_, List.mem_append_right _ (.head _), now, moved⟩
    · exact ⟨q, List.mem_append_left _ hq, now', there⟩

theorem Paths.step_holds {order : Option Order} {s' : Paths} (follows : course.Follows code parts)
    (sound : s.Sound vs course)
    (began : Began layout parts course.cells start vs) (h : s.step code (lines code) layout order = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧
      (s.Open vs course → s'.Open vs' course) := by
  have width := began.layout.width
  unfold Paths.step at h
  simp only [lines, Index.find_ofList] at h
  split at h
  · cases h
  · rename_i p rest hs
    obtain ⟨here, now, hp⟩ := sound.places p (hs ▸ .head _)
    let s0 : Paths := { s with places := rest }
    have sound0 : s0.Sound vs course :=
      ⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
        fun q hq => sound.places q (hs ▸ .tail _ hq)⟩
    -- the run is at this place, or at one of the others
    have others : s.Open vs course →
        here = true ∨ s0.Open vs course := by
      rintro ⟨q, hq, _, there⟩
      rw [hs] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inl (hp.guard.unique there.guard)
      · exact .inr ⟨q, hq, _, there⟩
    have inside {i : Instr} (hd : code[p.index]?.bind Encoded.decode = some i) : p.index < code.length := by
      apply Classical.byContradiction
      intro hn
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hd
    split at h
    · cases h
    · -- `ret`
      rename_i hd
      cases h
      have hs : RV32.step code parts p.index now =
          some (.exit ⟨read now.regs 1#5 &&& 0xfffffffe#32, now.regs, now.mem⟩) := by
        simp [RV32.step, hd]
      have there : ({ p with index := code.length } : Place).Holds vs course here now :=
        ⟨fun h => follows.exit (hp.run h) (inside hd) hs, hp.guard, hp.row⟩
      obtain ⟨vs', le, sound', open'⟩ := arrive_holds sound0 width there
      exact ⟨vs', le, sound', fun h => open' (others h)⟩
    · -- `j`
      rename_i offset hd
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨index, ht, rfl⟩ := h
      have hs : RV32.step code parts p.index now = some (.at index now) := by
        simp [RV32.step, hd, ht]
      have there : ({ p with index } : Place).Holds vs course here now :=
        ⟨fun h => follows.step (hp.run h) (inside hd) (target_lt ht) hs fun _ _ => rfl, hp.guard, hp.row⟩
      obtain ⟨vs', le, sound', open'⟩ := arrive_holds sound0 width there
      exact ⟨vs', le, sound', fun h => open' (others h)⟩
    · -- a branch
      rename_i c a b offset hd
      have go : here = true → course.Here
          (if c.eval (read now.regs a) (read now.regs b) then (forks code p.index offset).1
            else (forks code p.index offset).2) now := by
        intro h
        cases hb : c.eval (read now.regs a) (read now.regs b) with
        | true =>
          rw [ite_eq_left rfl]
          unfold forks
          cases ht : target code p.index offset with
          | none => exact follows.nowhere (hp.run h)
          | some index =>
            exact follows.step (hp.run h) (inside hd) (target_lt ht) (by simp [RV32.step, hd, ht, hb]) fun _ _ => rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          unfold forks
          dsimp only
          split
          · rename_i hnext
            exact follows.step (hp.run h) (inside hd) hnext (by simp [RV32.step, hd, hb]) fun _ _ => rfl
          · exact follows.nowhere (hp.run h)
      split at h
      · rename_i taken htaken
        cases h
        cases decided_holds sound0 hp htaken
        have there : Place.Holds
            { p with
              index := if c.eval (read now.regs a) (read now.regs b) then (forks code p.index offset).1
                else (forks code p.index offset).2 }
            vs course here now := ⟨go, hp.guard, hp.row⟩
        obtain ⟨vs', le, sound', open'⟩ := arrive_holds sound0 width there
        exact ⟨vs', le, sound', fun h => open' (others h)⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨taken, s1⟩, hcond, rfl⟩ := h
        obtain ⟨vs1, le1, sound1, places, hc⟩ := condition_holds sound0 hp hcond
        have there := hp.mono le1
        have goYes (h : here = true) (c : _ = true) := ite_eq_left c ▸ go h
        have goNo (h : here = true) (c : _ = false) := ite_eq_right (Bool.eq_false_iff.1 c) ▸ go h
        obtain ⟨vs2, le2, sound2, open2⟩ := fork_holds (order := order)
          (yes := { p with index := (forks code p.index offset).1 })
          (no := { p with index := (forks code p.index offset).2 }) sound1 width hc there.guard there.guard goYes goNo
          there.row there.row
        exact ⟨vs2, le1.trans le2, sound2,
          fun h => open2 ((others h).imp id fun h => h.mono le1 places)⟩
    · rename_i i hret hjump hbranch hd
      split at h
      · rename_i hnext
        split at h
        · -- a load or store
          rename_i row s1 hq
          cases h
          obtain ⟨vs1, now', le1, sound1, same, hs, rest, rows⟩ := access_holds sound0 began hp hd hq
          have there : ({ p with index := p.index + 1, row } : Place).Holds vs1 course
              here now' := ⟨fun h => follows.step (hp.run h) (by omega) hnext hs rest, hp.guard.mono le1, rows⟩
          obtain ⟨vs2, le2, sound2, open2⟩ := arrive_holds sound1 width there
          exact ⟨vs2, le1.trans le2, sound2, fun h => open2 ((others h).imp id fun h => h.mono le1 same)⟩
        split at h
        · -- an instruction that calculates
          rename_i t ht
          have hs : RV32.step code parts p.index now =
              some (.at (p.index + 1) ⟨exec now.regs i, now.mem⟩) := by
            cases i with
            | ret => exact absurd rfl hret
            | jump offset => exact absurd rfl (hjump offset)
            | branch c a b offset => exact absurd rfl (hbranch c a b offset)
            | load _ _ _ _ => cases ht
            | store _ _ _ _ => cases ht
            | reg | imm | lui => simp [RV32.step, hd]
          have ⟨sound1, rows⟩ := having_rows sound0 hp.row ht
          have le : vs <+: vs ++ newRows now.regs i := List.prefix_append ..
          have there : ({ p with index := p.index + 1, row := t.row } : Place).Holds
              (vs ++ newRows now.regs i) course here ⟨exec now.regs i, now.mem⟩ :=
            ⟨fun h => follows.step (hp.run h) (inside hd) hnext hs fun _ _ => rfl, hp.guard.mono le, rows⟩
          split at h
          · cases h
            obtain ⟨vs2, le2, sound2, open2⟩ := arrive_holds sound1 width there
            exact ⟨vs2, le.trans le2, sound2, fun h => open2 ((others h).imp id fun h => h.mono le rfl)⟩
          · rename_i rd hrd
            cases h
            have ⟨ne, bit⟩ := bit_holds (bit_of_splitAt hrd) now.regs
            obtain ⟨vs2, le2, sound2, open2⟩ := split_holds sound1 width there ne bit
            exact ⟨vs2, le.trans le2, sound2, fun h => open2 ((others h).imp id fun h => h.mono le rfl)⟩
        · -- a load or store in a table
          obtain ⟨⟨hit, row, s1⟩, hq, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨vs1, now', value, le1, sound1, same1, hhit, rows, yes⟩ := lookup_holds sound0 began hp hd hq
          cases hit with
          | none =>
            cases hhit
            have there : Place.Holds { p with index := p.index + 1, row } vs1 course here now' :=
              ⟨fun h => follows.step (hp.run h) (by omega) hnext (yes rfl).1 (yes rfl).2, hp.guard.mono le1, rows⟩
            obtain ⟨vs2, le2, sound2, open2⟩ := arrive_holds (order := order) sound1 width there
            exact ⟨vs2, le1.trans le2, sound2, fun h => open2 ((others h).imp id fun h => h.mono le1 same1)⟩
          | some hit =>
            obtain ⟨vs2, le2, sound2, same2, hthere⟩ := both_holds sound1 (hp.guard.mono le1) hhit
            have le := le1.trans le2
            obtain ⟨vs3, le3, sound3, same3, hmiss⟩ := both_holds sound2 (hp.guard.mono le) (hhit.mono le2).flip
            have le := le.trans le3
            have missed : Place.Holds { p with guard := ((s1.both p.guard hit).2.both p.guard hit.flip).1 } vs3
                course (here && !value) now :=
              ⟨fun h => hp.run (Bool.and_eq_true_iff.1 h).1, hmiss, (hp.mono le).row⟩
            have ⟨sound4, open4⟩ := leave_holds (order := order) follows sound3 missed
            have there : Place.Holds { p with index := p.index + 1, guard := (s1.both p.guard hit).1, row } vs3
                course (here && value) now' :=
              ⟨fun h => have ⟨h, on⟩ := Bool.and_eq_true_iff.1 h
                follows.step (hp.run h) (by omega) hnext (yes on).1 (yes on).2, hthere.mono le3,
                fun i hi => (rows i hi).mono (le2.trans le3)⟩
            obtain ⟨vs4, le4, sound5, open5⟩ := arrive_holds (order := order) sound4 width there
            refine ⟨vs4, le.trans le4, sound5, fun h => open5 ?_⟩
            rcases others h with rfl | h
            · cases value with
              | true => exact .inl rfl
              | false => exact .inr (open4 (.inl rfl))
            · exact .inr (open4 (.inr (h.mono le (same3.trans (same2.trans same1)))))
      · cases h

/--
What is true of code that was followed, for one input: with the numbers `vs` in the rows all clauses are
true, each place tells the truth about the run, and the run is at one of the places.
-/
structure Paths.Fits (s : Paths) (vs : List Word) (course : Course) : Prop where
  sound : s.Sound vs course
  one : s.Open vs course

theorem Paths.follow_fits {order : Option Order} {limit : Nat} {s' : Paths} (follows : course.Follows code parts)
    (fits : s.Fits vs course) (began : Began layout parts course.cells start vs)
    (h : Paths.follow code (lines code) layout order limit s = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Fits vs' course := by
  induction limit generalizing s vs with
  | zero =>
    cases h
    exact ⟨vs, List.prefix_rfl, fits⟩
  | succ limit ih =>
    unfold Paths.follow at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨vs, List.prefix_rfl, fits⟩
      · split at h
        · cases h
        · rename_i s1 hs
          rw [Paths.ready_eq] at h
          obtain ⟨vs1, le1, sound, one⟩ := step_holds follows fits.sound began hs
          obtain ⟨vs2, le2, fits'⟩ := ih ⟨sound, one fits.one⟩ (began.mono le1) h
          exact ⟨vs2, le1.trans le2, fits'⟩

theorem Paths.giveUp_fits {order : Option Order} (follows : course.Follows code parts) (fits : s.Fits vs course) :
    (s.giveUp code order).Fits vs course := by
  unfold Paths.giveUp
  split
  · exact fits
  · rename_i p rest hs
    split
    · have ⟨sound, q, hq, now, there⟩ := fits
      have sound0 : Paths.Sound { s with places := rest } vs course :=
        ⟨sound.next, sound.families, sound.known, sound.results, sound.sums, sound.facts,
          fun q hq => sound.places q (hs ▸ .tail _ hq)⟩
      obtain ⟨here, _, hp⟩ := sound.places p (hs ▸ .head _)
      have ⟨sound1, open1⟩ := leave_holds (order := order) follows sound0 hp
      refine ⟨sound1, open1 ?_⟩
      rw [hs] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inl (hp.guard.unique there.guard)
      · exact .inr ⟨q, hq, now, there⟩
    · exact fits

theorem Paths.along_fits {order : Option Order} {plan : List Nat} {s' : Paths} (follows : course.Follows code parts)
    (fits : s.Fits vs course) (began : Began layout parts course.cells start vs)
    (h : s.along code (lines code) layout order plan = some s') :
    ∃ vs', vs <+: vs' ∧ s'.Fits vs' course := by
  induction plan generalizing s vs with
  | nil =>
    cases h
    exact ⟨vs, List.prefix_rfl, fits⟩
  | cons limit plan ih =>
    unfold Paths.along at h
    split at h
    · cases h
    · rename_i s1 hs
      obtain ⟨vs1, le1, fits1⟩ := follow_fits follows fits began hs
      obtain ⟨vs2, le2, fits2⟩ := ih (giveUp_fits follows fits1) (began.mono le1) h
      exact ⟨vs2, le1.trans le2, fits2⟩

theorem Paths.start_fits {t : State} {facts : Index Fact} (h : Paths.start code t facts = some s)
    (next : t.next = vs.length) (fits : ∀ rows, Starts vs rows → t.Fits rows start.regs)
    (row : ∀ i < 32 + cells.length, Puts vs (t.row i) (held cells start i))
    (holds : ∀ d ∈ facts, d.Holds vs) : s.Fits vs (.of code parts cells start) := by
  unfold Paths.start at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have hc : 0 ≠ code.length := by
      intro h
      exact hc (by simpa using List.eq_nil_of_length_eq_zero h.symm)
    have here : ({ index := 0, guard := ⟨t.row 0, 0, false⟩, row := t.row } : Place).Holds vs
        (.of code parts cells start) true start := by
      refine ⟨fun _ => ⟨?_, fun _ _ => rfl⟩, ⟨by simp, fun rows hr => ?_⟩, row⟩
      · rw [ite_eq_right hc]
        exact fun _ h => h
      · have : rows (t.row 0) = 0#32 := (fits rows hr).row 0#5
        simp [Lit.eval, this]
    refine ⟨⟨next, fun rows hr => (fits rows hr).families, fun rows hr => (fits rows hr).known,
      fun rows hr => (fits rows hr).results, fun rows hr => (fits rows hr).sums, holds, ?_⟩,
      ⟨_, .head _, start, here⟩⟩
    intro q hq
    cases List.mem_singleton.1 hq
    exact ⟨true, start, here⟩

end Matchmark.Prove.Sat
