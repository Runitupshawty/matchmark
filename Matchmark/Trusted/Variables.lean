/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Trusted.Calls

/-!
# What the verdicts mean for code whose variables moved

Two builds of a program can have a global variable, a constant or a function at another address in each. A claim names
each of them: its address on the left, its address on the right, and its size. All else is as in `Calls.lean`.

- The code may use the bytes of the variables, each side at its own address.
- Byte `n` of a variable on the left and byte `n` of the same variable on the right are the same byte. A byte outside
  of both stacks and of all variables is the same byte at the same address on both sides, as in `Calls.lean`.
- A number in a register or in memory counts as the same if it is equal on both sides. A register or a word in a
  variable that the claim names as an address counts as the same if it is the address of the same byte on both sides,
  or the same number outside of all variables.

A claim without variables, without registers that hold an address and without values for `gp` asks what a claim of
`Calls.lean` asks. `docs/design/moved-variables.md` explains the definitions with examples.

In this file `S` and `s` belong to the first side, called left, and `T` and `t` to the second, called right.
-/

set_option autoImplicit false

namespace Matchmark.Variables

open RV32

/-! ## The question -/

/-- What a variable holds. -/
inductive Kind
  /-- data that the code may read and write, such as a global variable -/
  | data
  /-- data that the code may only read and that no function changes, such as a text or a table -/
  | constant
  /-- code, such as a function. Only its address counts. -/
  | code
  deriving DecidableEq, Repr

/-- A variable, a constant or a function that both programs have, each at its own address. -/
structure Variable where
  name : String
  /-- the address of its first byte on the left, -/
  left : Word
  /-- and on the right -/
  right : Word
  /-- how many bytes it has, the same on both sides -/
  size : Nat
  kind : Kind := .data
  /-- where the 4-byte words that hold an address begin, in bytes from the start of the variable -/
  addresses : List Nat := []
  deriving DecidableEq, Repr

/-- A function as in `Calls.lean`, with the registers in which it gets or returns an address. -/
structure Function extends Calls.Function where
  /-- registers among `args` and `mayRead` that hold an address when the function is called -/
  addressArgs : List Reg := []
  /-- registers among `results` that hold an address when the function returns -/
  addressResults : List Reg := []
  deriving DecidableEq, Repr

/-- The question put to Matchmark. -/
structure Claim where
  /-- the function that is compared -/
  function : Function
  /-- its code on the left, and the code of functions that it calls -/
  left : List Calls.Piece
  /-- the same on the right -/
  right : List Calls.Piece
  /-- the functions that are only named -/
  calls : List Function
  /-- the variables, constants and functions that are at another address on each side -/
  variables : List Variable
  /-- the value of `gp` on the left and on the right. Without it `gp` has the same value on both sides. -/
  gp : Option (Word × Word) := none
  deriving DecidableEq, Repr

/-! ## Places and values -/

/-- The bytes of the variable on the left. The code may write to them if they are data. -/
def Variable.leftBytes (x : Variable) : Region := ⟨x.left, x.size, x.kind == .data⟩

/-- The bytes of the variable on the right -/
def Variable.rightBytes (x : Variable) : Region := ⟨x.right, x.size, x.kind == .data⟩

/-- The address is in no variable on either side. -/
def Elsewhere (V : List Variable) (a : Word) : Prop :=
  ∀ x ∈ V, ¬ x.leftBytes.Has a 1 ∧ ¬ x.rightBytes.Has a 1

/-- The address is in neither stack and in no variable on either side. -/
def Outside (V : List Variable) (S T : Calls.Stack) (a : Word) : Prop :=
  ¬ S.Has a ∧ ¬ T.Has a ∧ Elsewhere V a

/--
`a` on the left and `b` on the right count as the address of the same byte: of the same place in the same variable,
or the same number outside of all variables. An address in a stack is such a number: it counts only where it is the
same number on both sides, and the stacks of the two sides are at other places.
-/
inductive SameAddress (V : List Variable) : Word → Word → Prop
  | variable {x : Variable} (h : x ∈ V) {n : Nat} (hn : n < x.size) :
      SameAddress V (x.left + .ofNat 32 n) (x.right + .ofNat 32 n)
  | outside {a : Word} (h : Elsewhere V a) : SameAddress V a a

/--
The byte at `a` on the left and the byte at `b` on the right are the same byte to a function with this memory: they
have the same place in the same part, or in the same variable that holds data, or they are one address outside of
the stacks and of all variables.
-/
inductive Partners (V : List Variable) (memory : List Calls.Memory) (S T : Calls.Stack) (r q : Regs) :
    Word → Word → Prop
  | part {p : Calls.Memory} (h : p ∈ memory) {n : Nat} (hn : n < p.size) :
      Partners V memory S T r q ((p.region r).base + .ofNat 32 n) ((p.region q).base + .ofNat 32 n)
  | variable {x : Variable} (h : x ∈ V) (data : x.kind ≠ .code) {n : Nat} (hn : n < x.size) :
      Partners V memory S T r q (x.left + .ofNat 32 n) (x.right + .ofNat 32 n)
  | outside {a : Word} (h : Outside V S T a) : Partners V memory S T r q a a

/-- Where the words that hold an address begin, of those that lie inside of the variable. Code has none. -/
def Variable.words (x : Variable) : List Nat :=
  if x.kind = .code then [] else x.addresses.filter (· + 4 ≤ x.size)

/-- The byte at this address on the left is a byte of a word that holds an address. -/
def InWord (V : List Variable) (a : Word) : Prop :=
  ∃ x ∈ V, ∃ o ∈ x.words, ∃ k < 4, a = x.left + .ofNat 32 (o + k)

/--
The memory `m` on the left and `n` on the right hold the same: the same bytes at partners, except in words that hold
an address, and the address of the same byte in each of those words.
-/
structure SameMemory (V : List Variable) (memory : List Calls.Memory) (S T : Calls.Stack) (r q : Regs) (m n : Mem) :
    Prop where
  bytes : ∀ a b, Partners V memory S T r q a b → ¬ InWord V a → m a = n b
  words : ∀ x ∈ V, ∀ o ∈ x.words,
    SameAddress V (readMem m (x.left + .ofNat 32 o) 4) (readMem n (x.right + .ofNat 32 o) 4)

/-- The value `v` on the left and `w` on the right are the same: the address of the same byte, or the same number. -/
def SameValue (V : List Variable) (address : Bool) (v w : Word) : Prop :=
  if address then SameAddress V v w else v = w

/-- The register `i` holds an address when the function is called. -/
def Function.addressAtCall (f : Function) (i : Reg) : Bool :=
  i ∈ f.addressArgs

/--
The register `i` holds an address when the function returns: a result if the function names it in `addressResults`,
and any other register if it held an address at the call.
-/
def Function.addressAtReturn (f : Function) (i : Reg) : Bool :=
  if i ∈ f.results then i ∈ f.addressResults else i ∈ f.addressArgs

/-- `gp` has the value that the claim gives for each side, or the same value on both sides. -/
def Claim.GlobalPointer (c : Claim) (r q : Regs) : Prop :=
  match c.gp with
  | some (left, right) => read r 3#5 = left ∧ read q 3#5 = right
  | none => read r 3#5 = read q 3#5

/-- On each side, no two variables share a byte, and no variable has a byte in the stack. -/
def Claim.Apart (c : Claim) (S T : Calls.Stack) : Prop :=
  ∀ x ∈ c.variables, ∀ a,
    (x.leftBytes.Has a 1 → ¬ S.Has a ∧ ∀ y ∈ c.variables, y.leftBytes.Has a 1 → y = x) ∧
    (x.rightBytes.Has a 1 → ¬ T.Has a ∧ ∀ y ∈ c.variables, y.rightBytes.Has a 1 → y = x)

/-! ## Calls -/

/-- The function cannot tell a call in `s` on the left from a call in `t` on the right. -/
structure Claim.Alike (c : Claim) (f : Function) (S T : Calls.Stack) (s t : State) : Prop where
  left : f.Ready S s.regs
  right : f.Ready T t.regs
  apart : c.Apart S T
  /-- `tp` has the same role in all functions -/
  registers : ∀ i, i ∈ f.args ∨ i ∈ f.mayRead ∨ i = 4#5 →
    SameValue c.variables (f.addressAtCall i) (read s.regs i) (read t.regs i)
  gp : c.GlobalPointer s.regs t.regs
  memory : SameMemory c.variables (f.memory.filter (·.use ≠ .fill)) S T s.regs t.regs s.mem t.mem
  /-- bytes that are one byte on one side are one byte on the other -/
  shape : ∀ a b a' b', Partners c.variables f.memory S T s.regs t.regs a b →
    Partners c.variables f.memory S T s.regs t.regs a' b' → (a = a' ↔ b = b')

/--
What the function does on the two sides, when it is called in `s` and `t`, which are alike, and returns in `s'` and
`t'`. All that is not named here can be anything, and can be different on the two sides.
-/
structure Claim.Answers (c : Claim) (f : Function) (S T : Calls.Stack) (s t s' t' : State) : Prop where
  left : f.Keeps S s s'
  right : f.Keeps T t t'
  /-- no function changes a constant -/
  constants : ∀ x ∈ c.variables, x.kind = .constant → ∀ a,
    (x.leftBytes.Has a 1 → s'.mem a = s.mem a) ∧ (x.rightBytes.Has a 1 → t'.mem a = t.mem a)
  results : ∀ i ∈ f.results, SameValue c.variables (f.addressAtReturn i) (read s'.regs i) (read t'.regs i)
  memory : SameMemory c.variables (f.memory.filter (·.use ≠ .scratch)) S T s.regs t.regs s'.mem t'.mem

/-- The description of a function that is only named. A run knows it by the part that `Calls.lean` has. -/
def Claim.describe (c : Claim) (f : Calls.Function) : Function :=
  (c.calls.find? (·.toFunction = f)).getD { toFunction := f }

/-! ## Runs -/

/--
The left side, for the registers when the function that is compared is called. The code may use the variables that
are no code, at their addresses on the left, and what the function that is compared may use.
-/
def Claim.leftSide (c : Claim) (r : Regs) : Calls.Side :=
  ⟨c.left, c.calls.map fun f => (f.left, f.toFunction),
    (c.variables.filter (·.kind ≠ .code)).map (·.leftBytes) ++ c.function.regions r⟩

/-- The right side -/
def Claim.rightSide (c : Claim) (r : Regs) : Calls.Side :=
  ⟨c.right, c.calls.map fun f => (f.right, f.toFunction),
    (c.variables.filter (·.kind ≠ .code)).map (·.rightBytes) ++ c.function.regions r⟩

/-! ## The two statements -/

/--
From these two points on, both sides do the same for all that the named functions can answer. `s₀` and `t₀` are the
states when the function that is compared is called.
-/
inductive Claim.Same (c : Claim) (S T : Calls.Stack) (s₀ t₀ : State) : Calls.Point → Calls.Point → Prop
  /-- both return, each to its own caller, and a caller cannot tell the two sides apart -/
  | exit {p q : Calls.Point} {a b : Exit}
      (left : (c.leftSide s₀.regs).Stops p (.exit a)) (right : (c.rightSide t₀.regs).Stops q (.exit b))
      (backLeft : a.target = read s₀.regs 1#5 &&& 0xfffffffe#32)
      (backRight : b.target = read t₀.regs 1#5 &&& 0xfffffffe#32)
      (answers : c.Answers c.function S T s₀ t₀ ⟨a.regs, a.mem⟩ ⟨b.regs, b.mem⟩) : c.Same S T s₀ t₀ p q
  /-- both call the same function, which cannot tell the two sides apart, and the same holds after the call -/
  | call {p q : Calls.Point} {f : Calls.Function} {back back' : List Word} {s t : State}
      (left : (c.leftSide s₀.regs).Stops p (.call f back s))
      (right : (c.rightSide t₀.regs).Stops q (.call f back' t))
      (alike : c.Alike (c.describe f) S T s t)
      (rest : f.returns = true → ∀ s' t', c.Answers (c.describe f) S T s t s' t' →
        c.Same S T s₀ t₀ ((c.leftSide s₀.regs).comeBack (read s.regs 1#5) back s')
          ((c.rightSide t₀.regs).comeBack (read t.regs 1#5) back' t')) : c.Same S T s₀ t₀ p q

/--
Those who call the function cannot tell the two sides apart, wherever the two stacks are. At least one call must
count, so impossible conditions prove nothing.
-/
structure Claim.Equivalent (c : Claim) : Prop where
  someInput : ∃ S T s t, c.Alike c.function S T s t
  sameResult : ∀ S T s t, c.Alike c.function S T s t →
    c.Same S T s t (.at c.function.left [] s) (.at c.function.right [] t)

/--
`a` on the left and `b` on the right may be the address of the same byte: they are equal, or they have the same place
in a variable or just behind its end.
-/
def Near (V : List Variable) (a b : Word) : Prop :=
  a = b ∨ ∃ x ∈ V, ∃ n ≤ x.size, a = x.left + .ofNat 32 n ∧ b = x.right + .ofNat 32 n

/-- The values `v` and `w` are different numbers, or addresses that are not even near. -/
def OtherValue (V : List Variable) (address : Bool) (v w : Word) : Prop :=
  if address then ¬ Near V v w else v ≠ w

/-- A byte at `a` counts when the function returns, unless only `scratch` parts of its memory have it. -/
def Counts (memory : List Calls.Memory) (r : Regs) (a : Word) : Prop :=
  (∀ p ∈ memory, ¬ (p.region r).Has a 1) ∨ ∃ p ∈ memory, (p.region r).Has a 1 ∧ p.use ≠ .scratch

/-- The byte at `a` on the left is in a variable. -/
def InVariable (V : List Variable) (a : Word) : Prop :=
  ∃ x ∈ V, x.leftBytes.Has a 1

/--
The byte at `a` on the left and the byte at `b` on the right are in a word of 4 bytes, at the same place, that holds
another number on each side, and these numbers are near: they are the same place in a variable on each side. Such a
word may hold an address. The claim can say so only for words in variables, so elsewhere a difference in such a word
does not count for `different`.
-/
def UnmarkedAddress (V : List Variable) (m n : Mem) (a b : Word) : Prop :=
  ∃ k < 4, readMem m (a - .ofNat 32 k) 4 ≠ readMem n (b - .ofNat 32 k) 4 ∧
    Near V (readMem m (a - .ofNat 32 k) 4) (readMem n (b - .ofNat 32 k) 4)

/--
A call of the function that is compared which counts for `different`: both sides run on one stack, and the states
differ only in what moved: in the variables, in `gp`, and in registers that hold an address.
-/
structure Claim.Start (c : Claim) (S : Calls.Stack) (s t : State) : Prop where
  alike : c.Alike c.function S S s t
  back : read s.regs 1#5 = read t.regs 1#5
  registers : ∀ i, i ≠ 3#5 → i ∉ c.function.addressArgs → read s.regs i = read t.regs i
  addresses : ∀ i ∈ c.function.addressArgs, SameAddress c.variables (read s.regs i) (read t.regs i)
  memory : ∀ a, Elsewhere c.variables a → s.mem a = t.mem a

/--
Something that the named functions can answer makes the two sides differ. The left side began in the state `s₀` and
the right side in `t₀`, on the same stack.
-/
inductive Claim.Differ (c : Claim) (S : Calls.Stack) (s₀ t₀ : State) : Calls.Point → Calls.Point → Prop
  /-- both return, to different places or with different values in what counts -/
  | exit {p q : Calls.Point} {a b : Exit}
      (left : (c.leftSide s₀.regs).Stops p (.exit a)) (right : (c.rightSide t₀.regs).Stops q (.exit b))
      (alignedLeft : a.Aligned) (alignedRight : b.Aligned)
      (differ : a.target ≠ b.target ∨
        (∃ i, (i ∈ Calls.kept ∨ i ∈ c.function.results) ∧ (i = 3#5 → c.gp = none) ∧
          OtherValue c.variables (c.function.addressAtReturn i) (read a.regs i) (read b.regs i)) ∨
        (∃ x y, Partners c.variables (c.function.memory.filter (·.use ≠ .scratch)) S S s₀.regs t₀.regs x y ∧
          ¬ InWord c.variables x ∧ a.mem x ≠ b.mem y ∧ Counts c.function.memory s₀.regs x ∧
          (InVariable c.variables x ∨ ¬ UnmarkedAddress c.variables a.mem b.mem x y)) ∨
        ∃ x ∈ c.variables, ∃ o ∈ x.words,
          (∀ k < 4, Counts c.function.memory s₀.regs (x.left + .ofNat 32 (o + k))) ∧
          ¬ Near c.variables (readMem a.mem (x.left + .ofNat 32 o) 4) (readMem b.mem (x.right + .ofNat 32 o) 4)) :
      c.Differ S s₀ t₀ p q
  /-- one side calls a function, and the other side calls another one or returns -/
  | event {p q x y : Calls.Point} (left : (c.leftSide s₀.regs).Stops p x)
      (right : (c.rightSide t₀.regs).Stops q y)
      (coveredLeft : x.Covered S) (coveredRight : y.Covered S) (differ : x.called ≠ y.called) : c.Differ S s₀ t₀ p q
  /-- both call the same function, with a difference in something that it reads for certain -/
  | arguments {p q : Calls.Point} {f : Calls.Function} {back back' : List Word} {s t : State}
      (left : (c.leftSide s₀.regs).Stops p (.call f back s))
      (right : (c.rightSide t₀.regs).Stops q (.call f back' t))
      (readyLeft : (c.describe f).Ready S s.regs) (readyRight : (c.describe f).Ready S t.regs)
      (differ : (∃ i ∈ (c.describe f).args,
          OtherValue c.variables ((c.describe f).addressAtCall i) (read s.regs i) (read t.regs i)) ∨
        ∃ p ∈ (c.describe f).memory, p.use ≠ .fill ∧ ∃ n < p.size,
          ¬ InWord c.variables ((p.region s.regs).base + .ofNat 32 n) ∧
          s.mem ((p.region s.regs).base + .ofNat 32 n) ≠ t.mem ((p.region t.regs).base + .ofNat 32 n) ∧
          (InVariable c.variables ((p.region s.regs).base + .ofNat 32 n) ∨
            ¬ UnmarkedAddress c.variables s.mem t.mem ((p.region s.regs).base + .ofNat 32 n)
              ((p.region t.regs).base + .ofNat 32 n))) :
      c.Differ S s₀ t₀ p q
  /-- both call the same function, which cannot tell the two sides apart, and they differ after the call -/
  | later {p q : Calls.Point} {f : Calls.Function} {back back' : List Word} {s t s' t' : State}
      (left : (c.leftSide s₀.regs).Stops p (.call f back s))
      (right : (c.rightSide t₀.regs).Stops q (.call f back' t))
      (alike : c.Alike (c.describe f) S S s t) (returns : f.returns = true)
      (answers : c.Answers (c.describe f) S S s t s' t')
      (registers : ∀ i, i ∉ Calls.kept → i ∉ (c.describe f).addressResults → read s'.regs i = read t'.regs i)
      (leftovers : ∀ a, f.Leftover S s.regs a → f.Leftover S t.regs a → s'.mem a = t'.mem a)
      (rest : c.Differ S s₀ t₀ ((c.leftSide s₀.regs).comeBack (read s.regs 1#5) back s')
        ((c.rightSide t₀.regs).comeBack (read t.regs 1#5) back' t')) : c.Differ S s₀ t₀ p q

/--
There is a call that counts, and there are answers of the named functions, so that the two sides differ: in what they
return, in the functions that they call, or in what they give to such a function.
-/
def Claim.Different (c : Claim) : Prop :=
  ∃ S s t, c.Start S s t ∧ c.Differ S s t (.at c.function.left [] s) (.at c.function.right [] t)

end Matchmark.Variables
