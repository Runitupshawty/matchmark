/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Claim

/-!
# What the verdicts mean for code that calls other functions

A called function whose code is part of the claim is run like the rest. A function that the claim only names is
known by its description: what it reads, what it may change, and which of it counts. A call of such a function is
an event. Both sides have to call the same functions, in the same order, with the same arguments and the same
memory. After each call both sides go on with the same unknown results.

Each side has a stack of its own. The two stacks can be at any two places, so an address in the stack is a different
number on each side, and code that shows such an address to others is not `Equivalent`.

In this file `S` and `s` belong to the first side, called left, and `T` and `t` to the second, called right.
`docs/design/calls.md` explains the definitions with examples. No answer of Matchmark uses them.
-/

set_option autoImplicit false

namespace Matchmark.Calls

open RV32

/-! ## The question -/

/-- What a function does with a part of memory. -/
inductive Use
  /-- it reads it -/
  | read
  /-- it reads it and writes to it -/
  | write
  /-- it writes every byte of it, and does not read what was there before -/
  | fill
  /-- it reads it, and what it leaves there does not count, as with arguments on the stack -/
  | scratch
  deriving DecidableEq, Repr

/-- A part of memory that a function gets from its caller. -/
structure Memory where
  /-- the part begins at the address in this register when the function is called, -/
  reg : Reg
  /-- plus this number -/
  offset : Word
  /-- how many bytes it has -/
  size : Nat
  use : Use
  deriving DecidableEq, Repr

/-- The addresses of the part, for the registers when the function is called. -/
def Memory.region (p : Memory) (r : Regs) : Region :=
  ⟨read r p.reg + p.offset, p.size, p.use != .read⟩

/-- A function, described for those who call it. -/
structure Function where
  name : String
  /-- the address of its first instruction on the left, -/
  left : Word
  /-- and on the right -/
  right : Word
  /-- registers that it reads -/
  args : List Reg
  /-- registers that it may read. Whether it does is not known. -/
  mayRead : List Reg := []
  /-- registers in which it returns something -/
  results : List Reg
  /-- memory in the stack of its caller, and other memory that it reads for certain -/
  memory : List Memory := []
  /-- what holds for the registers at each call -/
  assume : List Cond := []
  /-- how many bytes below the stack pointer it uses, together with the functions that it calls -/
  stack : Nat := 0
  /-- `false` for a function that never returns, such as `abort` -/
  returns : Bool := true
  deriving DecidableEq, Repr

/-- Instructions that follow each other in memory. -/
structure Piece where
  /-- the address of the first byte -/
  start : Word
  code : List Encoded
  deriving DecidableEq, Repr

/-- The question put to Matchmark. -/
structure Claim where
  /-- the function that is compared -/
  function : Function
  /-- its code on the left, and the code of functions that it calls -/
  left : List Piece
  /-- the same on the right -/
  right : List Piece
  /-- the functions that are only named -/
  calls : List Function
  deriving DecidableEq, Repr

/-! ## Runs -/

/-- The instruction that starts at this address. -/
def fetch (code : List Piece) (pc : Word) : Option Encoded :=
  code.findSome? fun piece => (startingAt piece.code (pc - piece.start).toNat).bind (piece.code[·]?)

/--
How far a call jumps, counted from its own first byte. `jal ra` is a `jal` without a register in which only the
bits for the register are different, and `c.jal` is a `c.j` with another first bit.
-/
def callOffset (i : Encoded) : Option Word :=
  let jump := match i with
    | .word w => if w &&& 0xfff#32 = 0x0ef#32 then decode (w &&& 0xfffff07f#32) else none
    | .half h => if h &&& 0xe003#16 = 0x2001#16 then decodeHalf (h ||| 0x8000#16) else none
  match jump with
  | some (.jump offset) => some offset
  | _ => none

/-- Where a run is. `back` has the addresses to which the open calls return, the latest first. -/
inductive Point
  /-- before the instruction at this address -/
  | at (pc : Word) (back : List Word) (s : State)
  /-- at the call of a function that is only named -/
  | call (f : Function) (back : List Word) (s : State)
  /-- the function that is compared returned -/
  | exit (e : Exit)
  /-- the code does something that the model does not cover -/
  | stuck

/-- What a run on one side needs to know. -/
structure Side where
  code : List Piece
  /-- the functions that are only named, and the address of each -/
  named : List (Word × Function)
  /-- the memory that the code may use -/
  memory : List Region

/-- The run goes on at this address. If a function starts there that is only named, this is a call of it. -/
def Side.goTo (side : Side) (pc : Word) (back : List Word) (s : State) : Point :=
  match side.named.find? (·.1 = pc) with
  | some (_, f) => .call f back s
  | none => .at pc back s

/-- A function returns with this address in `ra`. Only the latest open call can be the one that ends. -/
def Side.comeBack (side : Side) (ra : Word) (back : List Word) (s : State) : Point :=
  let target := ra &&& 0xfffffffe#32
  match back with
  | [] => .exit ⟨target, s.regs, s.mem⟩
  | latest :: rest => if target = latest then side.goTo latest rest s else .stuck

/-- Runs the instruction at this address. -/
def Side.next (side : Side) (pc : Word) (back : List Word) (s : State) : Point :=
  match fetch side.code pc with
  | none => .stuck
  | some i =>
    let after := pc + .ofNat 32 i.size
    match callOffset i, i.decode with
    | some offset, _ => side.goTo (pc + offset) (after :: back) ⟨write s.regs 1#5 after, s.mem⟩
    | none, some (.branch c a b offset) =>
      side.goTo (if c.eval (read s.regs a) (read s.regs b) then pc + offset else after) back s
    | none, some (.jump offset) => side.goTo (pc + offset) back s
    | none, some .ret => side.comeBack (read s.regs 1#5) back s
    | none, _ =>
      match step [i] side.memory 0 s with
      | some (.at _ s) => side.goTo after back s
      | _ => .stuck

/-- From the first point the run gets to the second, which is the next call or the end. -/
inductive Side.Stops (side : Side) : Point → Point → Prop
  | call {f : Function} {back : List Word} {s : State} : side.Stops (.call f back s) (.call f back s)
  | exit {e : Exit} : side.Stops (.exit e) (.exit e)
  | next {pc : Word} {back : List Word} {s : State} {p : Point} (rest : side.Stops (side.next pc back s) p) :
      side.Stops (.at pc back s) p

/-! ## Calls -/

/-- A stack: the addresses from `low` up to, but not including, `high`. -/
structure Stack where
  low : Nat
  high : Nat

def Stack.Has (S : Stack) (a : Word) : Prop :=
  S.low ≤ a.toNat ∧ a.toNat < S.high

/-- The byte is in the stack below the stack pointer. A function that is called can use it for itself. -/
def Stack.Free (S : Stack) (r : Regs) (a : Word) : Prop :=
  S.low ≤ a.toNat ∧ a.toNat < (read r 2#5).toNat

/-- Whether the description covers a call with these registers, for one side and its stack. -/
structure Function.Ready (f : Function) (S : Stack) (r : Regs) : Prop where
  aligned : (read r 2#5).toNat % 16 = 0
  room : S.low + f.stack ≤ (read r 2#5).toNat
  inside : (read r 2#5).toNat ≤ S.high
  memory : ∀ p ∈ f.memory, ∀ a, (p.region r).Has a 1 → ¬ S.Free r a
  /-- a part that is found from `sp` is in the stack -/
  arguments : ∀ p ∈ f.memory, p.reg = 2#5 → ∀ a, (p.region r).Has a 1 → S.Has a
  assume : ∀ cond ∈ f.assume, cond.Holds r

/--
The byte at the first address on the left and the byte at the second on the right are the same byte to a function
with this memory: they have the same place in the same part, or they are one address outside of both stacks.
-/
inductive Partners (memory : List Memory) (S T : Stack) (r q : Regs) : Word → Word → Prop
  | part {p : Memory} (h : p ∈ memory) {n : Nat} (hn : n < p.size) :
      Partners memory S T r q ((p.region r).base + .ofNat 32 n) ((p.region q).base + .ofNat 32 n)
  | outside {a : Word} (left : ¬ S.Has a) (right : ¬ T.Has a) : Partners memory S T r q a a

/-- The function cannot tell a call in `s` on the left from a call in `t` on the right. -/
structure Function.Alike (f : Function) (S T : Stack) (s t : State) : Prop where
  left : f.Ready S s.regs
  right : f.Ready T t.regs
  /-- `gp` and `tp` have the same role in all functions -/
  registers : ∀ i, i ∈ f.args ∨ i ∈ f.mayRead ∨ i = 3#5 ∨ i = 4#5 → read s.regs i = read t.regs i
  bytes : ∀ a b, Partners (f.memory.filter (·.use ≠ .fill)) S T s.regs t.regs a b → s.mem a = t.mem b
  /-- parts that share a byte on one side share the same byte on the other -/
  shape : ∀ a b a' b', Partners f.memory S T s.regs t.regs a b → Partners f.memory S T s.regs t.regs a' b' →
    (a = a' ↔ b = b')

/-- The registers that a function has to leave as they were: `sp`, `gp`, `tp` and `s0` to `s11`. -/
def kept : List Reg :=
  [2#5, 3#5, 4#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

/-- What a call in the state `s` leaves as it was, when the state after it is `s'`. -/
structure Function.Keeps (f : Function) (S : Stack) (s s' : State) : Prop where
  registers : ∀ i ∈ kept, i ∉ f.results → read s'.regs i = read s.regs i
  /-- the stack of the caller, except for the parts of memory that the function gets to write to -/
  bytes : ∀ a, S.Has a → ¬ S.Free s.regs a → (∀ p ∈ f.memory, (p.region s.regs).Has a 1 → p.use = .read) →
    s'.mem a = s.mem a

/--
What the function does on the two sides, when it is called in `s` and `t`, which are alike, and returns in `s'` and
`t'`. All that is not named here can be anything, and can be different on the two sides.
-/
structure Function.Answers (f : Function) (S T : Stack) (s t s' t' : State) : Prop where
  left : f.Keeps S s s'
  right : f.Keeps T t t'
  results : ∀ i ∈ f.results, read s'.regs i = read t'.regs i
  bytes : ∀ a b, Partners (f.memory.filter (·.use ≠ .scratch)) S T s.regs t.regs a b → s'.mem a = t'.mem b

/-! ## The two statements -/

/-- The memory that the code of the function may use: what its caller gives it, and its own part of the stack. -/
def Function.regions (f : Function) (r : Regs) : List Region :=
  ⟨read r 2#5 - .ofNat 32 f.stack, f.stack, true⟩ :: f.memory.map (·.region r)

/-- The left side, for the registers when the function that is compared is called. -/
def Claim.leftSide (c : Claim) (r : Regs) : Side :=
  ⟨c.left, c.calls.map fun f => (f.left, f), c.function.regions r⟩

/-- The right side -/
def Claim.rightSide (c : Claim) (r : Regs) : Side :=
  ⟨c.right, c.calls.map fun f => (f.right, f), c.function.regions r⟩

/--
From these two points on, both sides do the same for all that the named functions can answer. `s₀` and `t₀` are the
states when the function that is compared is called.
-/
inductive Claim.Same (c : Claim) (S T : Stack) (s₀ t₀ : State) : Point → Point → Prop
  /-- both return, each to its own caller, and a caller cannot tell the two sides apart -/
  | exit {p q : Point} {a b : Exit}
      (left : (c.leftSide s₀.regs).Stops p (.exit a)) (right : (c.rightSide t₀.regs).Stops q (.exit b))
      (backLeft : a.target = read s₀.regs 1#5 &&& 0xfffffffe#32)
      (backRight : b.target = read t₀.regs 1#5 &&& 0xfffffffe#32)
      (answers : c.function.Answers S T s₀ t₀ ⟨a.regs, a.mem⟩ ⟨b.regs, b.mem⟩) : c.Same S T s₀ t₀ p q
  /-- both call the same function, which cannot tell the two sides apart, and the same holds after the call -/
  | call {p q : Point} {f : Function} {back back' : List Word} {s t : State}
      (left : (c.leftSide s₀.regs).Stops p (.call f back s))
      (right : (c.rightSide t₀.regs).Stops q (.call f back' t))
      (alike : f.Alike S T s t)
      (rest : f.returns = true → ∀ s' t', f.Answers S T s t s' t' →
        c.Same S T s₀ t₀ ((c.leftSide s₀.regs).comeBack (read s.regs 1#5) back s')
          ((c.rightSide t₀.regs).comeBack (read t.regs 1#5) back' t')) : c.Same S T s₀ t₀ p q

/--
Those who call the function cannot tell the two sides apart, wherever the two stacks are. At least one call must
count, so impossible conditions prove nothing.
-/
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ S T s t, c.function.Alike S T s t
  sameResult : ∀ S T s t, c.function.Alike S T s t →
    c.Same S T s t (.at c.function.left [] s) (.at c.function.right [] t)

/-- What the called function can see at such a point: which function it is, or none at the end. -/
def Point.called : Point → Option Function
  | .call f _ _ => some f
  | _ => none

/-- Whether this is a call that the description covers, or a return to a multiple of four. -/
def Point.Covered (S : Stack) : Point → Prop
  | .call f _ s => f.Ready S s.regs
  | .exit e => e.Aligned
  | _ => False

/-- A byte that the function may leave in any state, for the registers when it is called. -/
def Function.Leftover (f : Function) (S : Stack) (r : Regs) (a : Word) : Prop :=
  (S.Free r a ∨ ∃ p ∈ f.memory, (p.region r).Has a 1) ∧
    ∀ p ∈ f.memory, (p.region r).Has a 1 → p.use = .scratch

/--
Something that the named functions can answer makes the two sides differ. Both sides began in the state `s₀`, on the
same stack.
-/
inductive Claim.Differ (c : Claim) (S : Stack) (s₀ : State) : Point → Point → Prop
  /-- both return, to different places or with different values in what counts -/
  | exit {p q : Point} {a b : Exit}
      (left : (c.leftSide s₀.regs).Stops p (.exit a)) (right : (c.rightSide s₀.regs).Stops q (.exit b))
      (alignedLeft : a.Aligned) (alignedRight : b.Aligned)
      (differ : a.target ≠ b.target ∨ (∃ i, (i ∈ kept ∨ i ∈ c.function.results) ∧ read a.regs i ≠ read b.regs i) ∨
        ∃ address, a.mem address ≠ b.mem address ∧
          ((¬ S.Has address ∧ ∀ p ∈ c.function.memory, ¬ (p.region s₀.regs).Has address 1) ∨
            ∃ p ∈ c.function.memory, (p.region s₀.regs).Has address 1 ∧ p.use ≠ .scratch)) : c.Differ S s₀ p q
  /-- one side calls a function, and the other side calls another one or returns -/
  | event {p q x y : Point} (left : (c.leftSide s₀.regs).Stops p x) (right : (c.rightSide s₀.regs).Stops q y)
      (coveredLeft : x.Covered S) (coveredRight : y.Covered S) (differ : x.called ≠ y.called) : c.Differ S s₀ p q
  /-- both call the same function, with a difference in something that it reads for certain -/
  | arguments {p q : Point} {f : Function} {back back' : List Word} {s t : State}
      (left : (c.leftSide s₀.regs).Stops p (.call f back s))
      (right : (c.rightSide s₀.regs).Stops q (.call f back' t))
      (readyLeft : f.Ready S s.regs) (readyRight : f.Ready S t.regs)
      (differ : (∃ i ∈ f.args, read s.regs i ≠ read t.regs i) ∨
        ∃ p ∈ f.memory, p.use ≠ .fill ∧ ∃ n < p.size,
          s.mem ((p.region s.regs).base + .ofNat 32 n) ≠ t.mem ((p.region t.regs).base + .ofNat 32 n)) :
      c.Differ S s₀ p q
  /-- both call the same function, which cannot tell the two sides apart, and they differ after the call -/
  | later {p q : Point} {f : Function} {back back' : List Word} {s t s' t' : State}
      (left : (c.leftSide s₀.regs).Stops p (.call f back s))
      (right : (c.rightSide s₀.regs).Stops q (.call f back' t))
      (alike : f.Alike S S s t) (returns : f.returns = true) (answers : f.Answers S S s t s' t')
      (registers : ∀ i, i ∉ kept → read s'.regs i = read t'.regs i)
      (leftovers : ∀ a, f.Leftover S s.regs a → f.Leftover S t.regs a → s'.mem a = t'.mem a)
      (rest : c.Differ S s₀ ((c.leftSide s₀.regs).comeBack (read s.regs 1#5) back s')
        ((c.rightSide s₀.regs).comeBack (read t.regs 1#5) back' t')) : c.Differ S s₀ p q

/--
There is a call that counts, and there are answers of the named functions, so that the two sides differ: in what they
return, in the functions that they call, or in what they give to such a function.
-/
def Claim.Different (c : Claim) : Prop :=
  ∃ S s, c.function.Ready S s.regs ∧ c.Differ S s (.at c.function.left [] s) (.at c.function.right [] s)

/-- A run cannot come to two different calls or ends. -/
theorem Side.Stops.unique {side : Side} {p x y : Point} (hx : side.Stops p x) (hy : side.Stops p y) : x = y := by
  induction hx with
  | call => cases hy; rfl
  | exit => cases hy; rfl
  | next _ ih => cases hy with | next rest => exact ih rest

end Matchmark.Calls
