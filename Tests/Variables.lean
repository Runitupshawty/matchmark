/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Variables

/-!
Small pairs of functions whose variables moved, and what the definitions in `Matchmark/Trusted/Variables.lean` answer
for them. Each expected answer is a theorem, so this file compiles only while the definitions give these answers. The
machine code is from an assembler.
-/

namespace Tests.Variables

open Matchmark RV32 Matchmark.Variables Matchmark.Calls

/-- The function that is compared. Its code starts at 0x1000 on the left and at 0x2000 on the right. -/
def f : Matchmark.Variables.Function :=
  { name := "f", left := 0x1000#32, right := 0x2000#32, args := [], results := [], stack := 0 }

/-- A claim about `f` with this code on each side and these variables. -/
def claim (f : Matchmark.Variables.Function) (left right : List Word) (variables : List Variable) :
    Matchmark.Variables.Claim :=
  { function := f, left := [⟨0x1000#32, left.map .word⟩], right := [⟨0x2000#32, right.map .word⟩], calls := [],
    variables }

/-- A variable of four bytes: `x` at 0x9000 on the left and at 0xa000 on the right -/
def x : Variable := { name := "x", left := 0x9000#32, right := 0xa000#32, size := 4 }

def stack : Stack := ⟨0x7000, 0x8000⟩

/-- One call of `f`: the return address is 0x100, the stack pointer 0x7f00, and memory holds zeros. -/
def start : State :=
  ⟨fun i => if i = 1#5 then 0x100#32 else if i = 2#5 then 0x7f00#32 else 0#32, fun _ => 0#8⟩

/-- Memory with these bytes, and zeros elsewhere -/
def table (bytes : List (Word × BitVec 8)) : Mem :=
  fun a => ((bytes.find? (·.1 = a)).map (·.2)).getD 0#8

/-- A byte that no entry of the table names holds zero. -/
theorem table_zero {bytes : List (Word × BitVec 8)} {G : List Region} {a : Word}
    (inside : ∀ e ∈ bytes, ∃ g ∈ G, g.Has e.1 1) (out : ∀ g ∈ G, ¬ g.Has a 1) : table bytes a = 0#8 := by
  unfold table
  cases found : bytes.find? (·.1 = a) with
  | none => rfl
  | some e =>
    obtain ⟨g, hg, has⟩ := inside e (List.mem_of_find?_eq_some found)
    have := List.find?_some found
    simp only [decide_eq_true_eq] at this
    exact absurd (this ▸ has) (out g hg)

/--
A call that counts, of a claim without parts, without registers that hold an address and without `gp`: the
registers of `start` on both sides, and memory with these bytes on the left and on the right.
-/
theorem alike_of_tables {c : Matchmark.Variables.Claim} {left right : List (Word × BitVec 8)}
    (ready : c.function.Ready stack start.regs) (apart : c.Apart stack stack) (noParts : c.function.memory = [])
    (registers : ∀ i, i ∈ c.function.args ∨ i ∈ c.function.mayRead ∨ i = 4#5 → i ∉ c.function.addressArgs)
    (gp : c.gp = none) (noWords : ∀ y ∈ c.variables, y.words = [])
    (insideLeft : ∀ e ∈ left, ∃ g ∈ c.variables.map (·.leftBytes), g.Has e.1 1)
    (insideRight : ∀ e ∈ right, ∃ g ∈ c.variables.map (·.rightBytes), g.Has e.1 1)
    (same : ∀ x ∈ c.variables, x.kind ≠ .code → ∀ n < x.size,
      table left (x.left + .ofNat 32 n) = table right (x.right + .ofNat 32 n)) :
    c.Alike c.function stack stack ⟨start.regs, table left⟩ ⟨start.regs, table right⟩ where
  left := ready
  right := ready
  apart := apart
  registers i hi := by simp [SameValue, Function.addressAtCall, registers i hi]
  gp := by simp [Claim.GlobalPointer, gp]
  memory := by
    refine ⟨fun a b hab _ => ?_, fun y hy o ho => by rw [noWords y hy] at ho; cases ho⟩
    rw [noParts] at hab
    cases hab with
    | part hp => cases hp
    | «variable» hx data hn => exact same _ hx data _ hn
    | outside out =>
      show table left a = table right a
      rw [table_zero insideLeft, table_zero insideRight]
      · simpa using fun x hx => (out.2.2 x hx).2
      · simpa using fun x hx => (out.2.2 x hx).1
  shape := by rw [noParts]; exact apart.shape

/-- Such a call counts for `different` too, if the tables differ only inside the variables. -/
theorem start_of_tables {c : Matchmark.Variables.Claim} {left right : List (Word × BitVec 8)}
    (alike : c.Alike c.function stack stack ⟨start.regs, table left⟩ ⟨start.regs, table right⟩)
    (noAddresses : c.function.addressArgs = [])
    (insideLeft : ∀ e ∈ left, ∃ g ∈ c.variables.map (·.leftBytes), g.Has e.1 1)
    (insideRight : ∀ e ∈ right, ∃ g ∈ c.variables.map (·.rightBytes), g.Has e.1 1) :
    c.Start stack ⟨start.regs, table left⟩ ⟨start.regs, table right⟩ where
  alike := alike
  back := rfl
  registers _ _ _ := rfl
  addresses i hi := by rw [noAddresses] at hi; cases hi
  memory a out := by
    show table left a = table right a
    rw [table_zero insideLeft, table_zero insideRight]
    · simpa using fun x hx => (out x hx).2
    · simpa using fun x hx => (out x hx).1

/-- A load or a store may use this address, which a run computes. -/
theorem at_address {parts : List Region} {a : Word} (b : Word) {n : Nat} {store : Bool} (h : a = b)
    (ok : allowed parts b n store = true) : allowed parts a n store = true :=
  h ▸ ok

/-! ## A counter that moved -/

/-- `x++`: `lui a5, 0x9; lw a4, 0(a5); addi a4, a4, 1; sw a4, 0(a5); ret`, and `lui a5, 0xa` on the right -/
def counter : Matchmark.Variables.Claim := claim f
  [0x000097b7#32, 0x0007a703#32, 0x00170713#32, 0x00e7a023#32, 0x00008067#32]
  [0x0000a7b7#32, 0x0007a703#32, 0x00170713#32, 0x00e7a023#32, 0x00008067#32] [x]

theorem counter_moved : counter.Equivalent := by
  refine ⟨⟨stack, stack, _, _, alike_of_tables (left := []) (right := []) (by decide)
    (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl (by decide) nofun nofun (by decide)⟩,
    fun S T s t alike => ?_⟩
  have leftRun := (stops_plain (pc' := 0x1004#32) (.lui 15#5 0x9000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_load (pc' := 0x1008#32) (op := .word) (base := 15#5) (rd := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x100c#32) (.imm .add 14#5 14#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x1010#32) (op := .word) (base := 15#5) (source := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9000#32 (by rfl) rfl) <|
    stops_ret rfl rfl rfl : (counter.leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_plain (pc' := 0x2004#32) (.lui 15#5 0xa000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_load (pc' := 0x2008#32) (op := .word) (base := 15#5) (rd := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x200c#32) (.imm .add 14#5 14#5 1#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x2010#32) (op := .word) (base := 15#5) (source := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa000#32 (by rfl) rfl) <|
    stops_ret rfl rfl rfl : (counter.rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun ?_ ?_ ⟨⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩,
    ⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩, ?_, nofun, ?_⟩
  · rfl
  · rfl
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · exact alike.apart.write_left (x := x) (by decide) (o := 0) (by decide) s.mem _ inStack
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · exact alike.apart.write_right (x := x) (by decide) (o := 0) (by decide) t.mem _ inStack
  · intro y hy kind
    simp only [counter, claim, List.mem_singleton] at hy
    subst hy
    cases kind
  · have same := alike.memory.read (x := x) (by decide) (by decide) (by decide) (o := 0) (by decide)
    show SameMemory _ _ _ _ _ _
      (writeMem s.mem (x.left + .ofNat 32 0) (readMem s.mem (x.left + .ofNat 32 0) 4 + 1#32) 4)
      (writeMem t.mem (x.right + .ofNat 32 0) (readMem t.mem (x.right + .ofNat 32 0) 4 + 1#32) 4)
    rw [same]
    exact alike.memory.write (by decide) alike.apart.shape (by decide) (by decide) (by decide) _

/-- A call of a claim with these variables, with zeros in memory. -/
theorem alike_of_zeros {c : Matchmark.Variables.Claim} (ready : c.function.Ready stack start.regs)
    (apart : c.Apart stack stack) (noParts : c.function.memory = [])
    (registers : ∀ i, i ∈ c.function.args ∨ i ∈ c.function.mayRead ∨ i = 4#5 → i ∉ c.function.addressArgs)
    (gp : c.gp = none) (noWords : ∀ y ∈ c.variables, y.words = []) :
    c.Alike c.function stack stack ⟨start.regs, table []⟩ ⟨start.regs, table []⟩ :=
  alike_of_tables ready apart noParts registers gp noWords nofun nofun fun _ _ _ _ _ => rfl

/-! ## Two variables that changed places -/

/-- `y` is where `x` is on the other side. -/
def y : Variable := { name := "y", left := 0xa000#32, right := 0x9000#32, size := 4 }

/--
`x = y`: `lui a5, 0xa; lw a4, 0(a5); lui a5, 0x9; sw a4, 0(a5); ret` on the left, and the same with `0x9` and `0xa`
the other way round on the right
-/
def swapped : Matchmark.Variables.Claim := claim f
  [0x0000a7b7#32, 0x0007a703#32, 0x000097b7#32, 0x00e7a023#32, 0x00008067#32]
  [0x000097b7#32, 0x0007a703#32, 0x0000a7b7#32, 0x00e7a023#32, 0x00008067#32] [x, y]

theorem swapped_places : swapped.Equivalent := by
  refine ⟨⟨stack, stack, _, _, alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl
    (by decide)⟩, fun S T s t alike => ?_⟩
  have leftRun := (stops_plain (pc' := 0x1004#32) (.lui 15#5 0xa000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_load (pc' := 0x1008#32) (op := .word) (base := 15#5) (rd := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x100c#32) (.lui 15#5 0x9000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x1010#32) (op := .word) (base := 15#5) (source := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9000#32 (by rfl) rfl) <|
    stops_ret rfl rfl rfl : (swapped.leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_plain (pc' := 0x2004#32) (.lui 15#5 0x9000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_load (pc' := 0x2008#32) (op := .word) (base := 15#5) (rd := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x200c#32) (.lui 15#5 0xa000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x2010#32) (op := .word) (base := 15#5) (source := 14#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa000#32 (by rfl) rfl) <|
    stops_ret rfl rfl rfl : (swapped.rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun rfl rfl ⟨⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩,
    ⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩, ?_, nofun, ?_⟩
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · exact alike.apart.write_left (x := x) (by decide) (o := 0) (by decide) s.mem _ inStack
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · exact alike.apart.write_right (x := x) (by decide) (o := 0) (by decide) t.mem _ inStack
  · intro v hv kind
    simp only [swapped, claim, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> cases kind
  · have same : readMem s.mem (y.left + .ofNat 32 0) Load.word.size =
        readMem t.mem (y.right + .ofNat 32 0) Load.word.size :=
      alike.memory.read (x := y) (by decide) (by decide) (by decide) (o := 0) (by decide)
    have left : RV32.read (exec s.regs (.lui 15#5 0xa000#32)) 15#5 + 0#32 = y.left + .ofNat 32 0 := rfl
    have right : RV32.read (exec t.regs (.lui 15#5 0x9000#32)) 15#5 + 0#32 = y.right + .ofNat 32 0 := rfl
    show SameMemory _ _ _ _ _ _
      (writeMem s.mem (x.left + .ofNat 32 0)
        (Load.word.extend (readMem s.mem (RV32.read (exec s.regs (.lui 15#5 0xa000#32)) 15#5 + 0#32) Load.word.size)) 4)
      (writeMem t.mem (x.right + .ofNat 32 0)
        (Load.word.extend (readMem t.mem (RV32.read (exec t.regs (.lui 15#5 0x9000#32)) 15#5 + 0#32) Load.word.size)) 4)
    rw [left, right, same]
    exact alike.memory.write (by decide) alike.apart.shape (by decide) (by decide) (by decide) _

/-! ## A loop over an array that moved -/

/-- An array of two words: `a` at 0x9000 on the left and at 0xa000 on the right -/
def array : Variable := { name := "a", left := 0x9000#32, right := 0xa000#32, size := 8 }

/--
`for (p = a; p != a + 2; p++) *p = 0;` as `lui a5, 0x9; addi a4, a5, 8; sw zero, 0(a5); addi a5, a5, 4;
bne a5, a4, -8; ret`, and `lui a5, 0xa` on the right. The loop runs twice.
-/
def loop : Matchmark.Variables.Claim := claim f
  [0x000097b7#32, 0x00878713#32, 0x0007a023#32, 0x00478793#32, 0xfee79ce3#32, 0x00008067#32]
  [0x0000a7b7#32, 0x00878713#32, 0x0007a023#32, 0x00478793#32, 0xfee79ce3#32, 0x00008067#32] [array]

theorem loop_moved : loop.Equivalent := by
  refine ⟨⟨stack, stack, _, _, alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl
    (by decide)⟩, fun S T s t alike => ?_⟩
  have leftRun := (stops_plain (pc' := 0x1004#32) (.lui 15#5 0x9000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_plain (pc' := 0x1008#32) (.imm .add 14#5 15#5 8#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x100c#32) (op := .word) (base := 15#5) (source := 0#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x1010#32) (.imm .add 15#5 15#5 4#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_branch (pc' := 0x1008#32) rfl rfl rfl (v := 0x9004#32) (v' := 0x9008#32) (by rfl) (by rfl) rfl <|
    stops_store (pc' := 0x100c#32) (op := .word) (base := 15#5) (source := 0#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0x9004#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x1010#32) (.imm .add 15#5 15#5 4#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_branch (pc' := 0x1014#32) rfl rfl rfl (v := 0x9008#32) (v' := 0x9008#32) (by rfl) (by rfl) rfl <|
    stops_ret rfl rfl rfl : (loop.leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_plain (pc' := 0x2004#32) (.lui 15#5 0xa000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_plain (pc' := 0x2008#32) (.imm .add 14#5 15#5 8#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_store (pc' := 0x200c#32) (op := .word) (base := 15#5) (source := 0#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa000#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x2010#32) (.imm .add 15#5 15#5 4#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_branch (pc' := 0x2008#32) rfl rfl rfl (v := 0xa004#32) (v' := 0xa008#32) (by rfl) (by rfl) rfl <|
    stops_store (pc' := 0x200c#32) (op := .word) (base := 15#5) (source := 0#5) (offset := 0#32) rfl rfl rfl
      (fun _ => rfl) (at_address 0xa004#32 (by rfl) rfl) <|
    stops_plain (pc' := 0x2010#32) (.imm .add 15#5 15#5 4#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_branch (pc' := 0x2014#32) rfl rfl rfl (v := 0xa008#32) (v' := 0xa008#32) (by rfl) (by rfl) rfl <|
    stops_ret rfl rfl rfl : (loop.rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun rfl rfl ⟨⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩,
    ⟨fun i hi _ => ?_, fun a inStack _ _ => ?_⟩, ?_, nofun, ?_⟩
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · show writeMem (writeMem s.mem (array.left + .ofNat 32 0) 0#32 4) (array.left + .ofNat 32 4) 0#32 4 a = s.mem a
    rw [alike.apart.write_left (x := array) (by decide) (o := 4) (by decide) _ _ inStack,
      alike.apart.write_left (x := array) (by decide) (o := 0) (by decide) _ _ inStack]
  · have other := (by decide : ∀ i ∈ kept, i ≠ 14#5 ∧ i ≠ 15#5) i hi
    simp [exec, RV32.read, write, other.1, other.2]
  · show writeMem (writeMem t.mem (array.right + .ofNat 32 0) 0#32 4) (array.right + .ofNat 32 4) 0#32 4 a = t.mem a
    rw [alike.apart.write_right (x := array) (by decide) (o := 4) (by decide) _ _ inStack,
      alike.apart.write_right (x := array) (by decide) (o := 0) (by decide) _ _ inStack]
  · intro v hv kind
    simp only [loop, claim, List.mem_singleton] at hv
    subst hv
    cases kind
  · show SameMemory _ _ _ _ _ _
      (writeMem (writeMem s.mem (array.left + .ofNat 32 0) 0#32 4) (array.left + .ofNat 32 4) 0#32 4)
      (writeMem (writeMem t.mem (array.right + .ofNat 32 0) 0#32 4) (array.right + .ofNat 32 4) 0#32 4)
    exact (alike.memory.write (by decide) alike.apart.shape (by decide) (by decide) (o := 0) (by decide) _).write
      (by decide) alike.apart.shape (by decide) (by decide) (o := 4) (by decide) _

/-! ## The address of a variable that moved -/

/-- `f` returns an address in `a0`. -/
def fAddress : Matchmark.Variables.Function := { f with results := [10#5], addressResults := [10#5] }

/-- `f` returns a number in `a0`. -/
def fNumber : Matchmark.Variables.Function := { f with results := [10#5] }

/-- `return &x;`: `lui a0, 0x9; ret` on the left and `lui a0, 0xa; ret` on the right -/
def address (f : Matchmark.Variables.Function) : Matchmark.Variables.Claim :=
  claim f [0x00009537#32, 0x00008067#32] [0x0000a537#32, 0x00008067#32] [x]

/-- A caller who gets the address uses it as one, and finds the same variable. -/
theorem address_returned : (address fAddress).Equivalent := by
  refine ⟨⟨stack, stack, _, _, alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl
    (by decide)⟩, fun S T s t alike => ?_⟩
  have leftRun := (stops_plain (pc' := 0x1004#32) (.lui 10#5 0x9000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl : ((address fAddress).leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_plain (pc' := 0x2004#32) (.lui 10#5 0xa000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl : ((address fAddress).rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun rfl rfl ⟨⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩,
    ⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩, ?_, fun i hi => ?_, alike.memory⟩
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [exec, RV32.read, write, other]
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [exec, RV32.read, write, other]
  · intro v hv kind
    simp only [address, claim, List.mem_singleton] at hv
    subst hv
    cases kind
  · obtain rfl := (by decide : ∀ i ∈ (address fAddress).function.results, i = 10#5) i hi
    exact sameValue_address (SameAddress.base (x := x) (by decide) (by decide))

/-- A caller who gets a number can tell the two sides apart. -/
theorem number_returned : (address fNumber).Different :=
  ⟨stack, _, _, start_of_tables (left := []) (right := [])
      (alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl (by decide)) rfl nofun nofun,
    .exit (Side.stops_at_exit 4 (target := 0x100#32) (by decide))
      (Side.stops_at_exit 4 (target := 0x100#32) (by decide))
      rfl rfl
      (.inr (.inl ⟨10#5, .inr (by decide), by decide, otherValue_number (by decide)⟩))⟩

/-- A claim that is `equivalent` is not `different`. -/
theorem counter_not_different : ¬ counter.Different := Claim.not_different_of_equivalent counter_moved

/-! ## Answers that a looser definition would get wrong -/

/--
`return &x + 4;`, the address just behind `x`: `lui a0, 0x9; addi a0, a0, 4; ret`, and `lui a0, 0xa` on the right.
On each side it is the address of the byte after `x`, and those two bytes need not be one byte.
-/
def pastEnd : Matchmark.Variables.Claim :=
  claim fAddress [0x00009537#32, 0x00450513#32, 0x00008067#32] [0x0000a537#32, 0x00450513#32, 0x00008067#32] [x]

theorem past_end_not_equivalent : ¬ pastEnd.Equivalent := by
  intro h
  have alike := alike_of_zeros (c := pastEnd) (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl
    (by decide)
  have leftRun := Side.stops_at_exit (side := pastEnd.leftSide start.regs)
    (p := .at 0x1000#32 [] ⟨start.regs, table []⟩) 4 (target := 0x100#32) (by decide)
  have rightRun := Side.stops_at_exit (side := pastEnd.rightSide start.regs)
    (p := .at 0x2000#32 [] ⟨start.regs, table []⟩) 4 (target := 0x100#32) (by decide)
  have apart : ∀ v w, SameAddress pastEnd.variables v w → v = 0x9004#32 → w = 0xa004#32 → False := by
    intro v w same left right
    cases same with
    | @«variable» z hz n hn =>
      simp only [pastEnd, claim, List.mem_singleton] at hz
      subst hz
      simp only [x] at hn left
      obtain _ | _ | _ | _ | n := n
      all_goals first | omega | exact absurd left (by decide)
    | outside => exact absurd (left.symm.trans right) (by decide)
  cases h.sameResult _ _ _ _ alike with
  | call left => cases leftRun.unique left
  | exit left right _ _ answers =>
    cases leftRun.unique left
    cases rightRun.unique right
    exact apart _ _ (SameValue.address (answers.results 10#5 (by decide))) (by decide) (by decide)

/--
`x = y` where the two variables changed places. The machine code is the same on both sides:
`lui a5, 0xa; lw a4, 0(a5); lui a5, 0x9; sw a4, 0(a5); ret`. On the right it means `y = x`.
-/
def sameCode : Matchmark.Variables.Claim := claim f
  [0x0000a7b7#32, 0x0007a703#32, 0x000097b7#32, 0x00e7a023#32, 0x00008067#32]
  [0x0000a7b7#32, 0x0007a703#32, 0x000097b7#32, 0x00e7a023#32, 0x00008067#32] [x, y]

/-- With `x = 1` and `y = 2`, the left side ends with `x = 2` and the right side with `x = 1`. -/
theorem same_code_differs : sameCode.Different :=
  ⟨stack, _, _, start_of_tables (left := [(0x9000#32, 1#8), (0xa000#32, 2#8)])
      (right := [(0xa000#32, 1#8), (0x9000#32, 2#8)])
      (alike_of_tables (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl (by decide) (by decide)
        (by decide) (by decide)) rfl (by decide) (by decide),
    .exit (Side.stops_at_exit 6 (target := 0x100#32) (by decide))
      (Side.stops_at_exit 6 (target := 0x100#32) (by decide))
      rfl rfl (.inr (.inr (.inl ⟨x.left + .ofNat 32 0, x.right + .ofNat 32 0, .variable (by decide) (by decide)
        (by decide), not_inWord (by decide) _, by decide, .inl (by decide), .inl ⟨x, by decide, by decide⟩⟩)))⟩

/-- Three variables, which are in another order on the right -/
def z : Variable := { name := "z", left := 0x9008#32, right := 0xa008#32, size := 4 }

/--
`return *((char *) &x + 4);`, the byte behind `x`: `lui a5, 0x9; lbu a0, 4(a5); ret` on the left, where `y` comes
after `x`, and `lui a5, 0xa; lbu a0, 8(a5); ret` on the right, where `x` is at 0xa004 and `z` comes after it
-/
def behind : Matchmark.Variables.Claim := claim fNumber
  [0x000097b7#32, 0x0047c503#32, 0x00008067#32] [0x0000a7b7#32, 0x0087c503#32, 0x00008067#32]
  [{ x with right := 0xa004#32 }, { y with left := 0x9004#32, right := 0xa000#32 }, z]

/-- With `y = 1` and `z = 2`, the left side reads 1 and the right side 2. -/
theorem byte_behind_differs : behind.Different :=
  ⟨stack, _, _, start_of_tables (left := [(0x9004#32, 1#8), (0x9008#32, 2#8)])
      (right := [(0xa000#32, 1#8), (0xa008#32, 2#8)])
      (alike_of_tables (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl (by decide) (by decide)
        (by decide) (by decide)) rfl (by decide) (by decide),
    .exit (Side.stops_at_exit 4 (target := 0x100#32) (by decide))
      (Side.stops_at_exit 4 (target := 0x100#32) (by decide))
      rfl rfl (.inr (.inl ⟨10#5, .inr (by decide), by decide, otherValue_number (by decide)⟩))⟩

/--
`return &y - &x;`: `lui a0, 0xa; lui a5, 0x9; sub a0, a0, a5; ret` on the left, and the same with `0x9` and `0xa`
the other way round on the right, where the variables changed places
-/
def distance : Matchmark.Variables.Claim := claim fNumber
  [0x0000a537#32, 0x000097b7#32, 0x40f50533#32, 0x00008067#32]
  [0x00009537#32, 0x0000a7b7#32, 0x40f50533#32, 0x00008067#32] [x, y]

/-- The left side returns 0x1000 and the right side -0x1000. -/
theorem distance_differs : distance.Different :=
  ⟨stack, _, _, start_of_tables (left := []) (right := [])
      (alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl (by decide)) rfl nofun nofun,
    .exit (Side.stops_at_exit 5 (target := 0x100#32) (by decide))
      (Side.stops_at_exit 5 (target := 0x100#32) (by decide))
      rfl rfl (.inr (.inl ⟨10#5, .inr (by decide), by decide, otherValue_number (by decide)⟩))⟩

/-- A variable `p` of four bytes, which holds no address for the claim -/
def p : Variable := { name := "p", left := 0xb000#32, right := 0xc000#32, size := 4 }

/--
`p = &x;`: `lui a5, 0x9; lui a4, 0xb; sw a5, 0(a4); ret` on the left, and `lui a5, 0xa; lui a4, 0xc` on the right.
The claim does not say that `p` holds an address.
-/
def stored : Matchmark.Variables.Claim := claim f
  [0x000097b7#32, 0x0000b737#32, 0x00f72023#32, 0x00008067#32]
  [0x0000a7b7#32, 0x0000c737#32, 0x00f72023#32, 0x00008067#32] [x, p]

/-- The second byte of `p` is 0x90 on the left and 0xa0 on the right. -/
theorem stored_address_differs : stored.Different :=
  ⟨stack, _, _, start_of_tables (left := []) (right := [])
      (alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl (by decide)) rfl nofun nofun,
    .exit (Side.stops_at_exit 5 (target := 0x100#32) (by decide))
      (Side.stops_at_exit 5 (target := 0x100#32) (by decide))
      rfl rfl (.inr (.inr (.inl ⟨p.left + .ofNat 32 1, p.right + .ofNat 32 1, .variable (by decide) (by decide)
        (by decide), not_inWord (by decide) _, by decide, .inl (by decide), .inl ⟨p, by decide, by decide⟩⟩)))⟩

/-! ## Addresses at the call and at the return -/

/-- `char get(char *p) { return *p; }`: `get` gets an address in `a0` and returns a number in `a0`. -/
def fRead : Matchmark.Variables.Function :=
  { f with args := [10#5], results := [10#5], memory := [⟨10#5, 0#32, 1, .read⟩], addressArgs := [10#5] }

/-- `lbu a0, 0(a0); ret` on both sides, with `x` at another address on each side -/
def readThrough : Matchmark.Variables.Claim :=
  claim fRead [0x00054503#32, 0x00008067#32] [0x00054503#32, 0x00008067#32] [x]

/-- Wherever `p` points, into `x` or elsewhere, both sides read the same byte. -/
theorem read_through_moved : readThrough.Equivalent := by
  have noWords : ∀ y ∈ readThrough.variables, y.words = [] := by decide
  refine ⟨⟨stack, stack, ⟨start.regs, table []⟩, ⟨start.regs, table []⟩,
    { left := by decide +kernel, right := by decide +kernel, apart := Claim.apart_of_bounds (by decide),
      registers := fun i hi => ?_, gp := by simp [Claim.GlobalPointer, readThrough, claim],
      memory := ⟨fun _ _ _ _ => rfl, fun y hy o ho => by rw [noWords y hy] at ho; cases ho⟩,
      shape := (Claim.apart_of_bounds (by decide)).shape_of_parts fun p hp => ?_ }⟩,
    fun S T s t alike => ?_⟩
  · rcases hi with hi | hi | rfl
    · obtain rfl := (by decide : ∀ i ∈ fRead.args, i = 10#5) i hi
      exact sameValue_address (.outside (by unfold Elsewhere; decide))
    · exact (List.not_mem_nil hi).elim
    · exact sameValue_number
  · obtain rfl := (by decide : ∀ p ∈ fRead.memory, p = ⟨10#5, 0#32, 1, .read⟩) p hp
    refine ⟨rfl, fun n hn => ?_⟩
    obtain rfl : n = 0 := by simp at hn; omega
    unfold Elsewhere
    decide
  have ok (r : Regs) (side : Calls.Side) (g : Region) (memory : side.memory = [g, ⟨read r 2#5 - 0#32, 0, true⟩,
      ⟨read r 10#5 + 0#32, 1, false⟩]) : allowed side.memory (read r 10#5 + 0#32) 1 false = true := by
    rw [memory]
    have inside : (read r 10#5 + 0#32 - (read r 10#5 + 0#32)).toNat + 1 ≤ 1 := by simp
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.mod_one _),
      List.any_eq_true.2 ⟨_, .tail _ (.tail _ (.head _)),
      Bool.and_eq_true_iff.2 ⟨decide_eq_true inside, rfl⟩⟩⟩
  have leftRun := (stops_load (pc' := 0x1004#32) (op := .byteUnsigned) (base := 10#5) (rd := 10#5) (offset := 0#32)
      rfl rfl rfl (fun _ => rfl) (ok s.regs _ _ rfl) <|
    stops_ret rfl rfl rfl : (readThrough.leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_load (pc' := 0x2004#32) (op := .byteUnsigned) (base := 10#5) (rd := 10#5) (offset := 0#32)
      rfl rfl rfl (fun _ => rfl) (ok t.regs _ _ rfl) <|
    stops_ret rfl rfl rfl : (readThrough.rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun rfl rfl ⟨⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩,
    ⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩, ?_, fun i hi => ?_, alike.memory⟩
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [RV32.read, write, other]
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [RV32.read, write, other]
  · intro v hv kind
    simp only [readThrough, claim, List.mem_singleton] at hv
    subst hv
    cases kind
  · obtain rfl := (by decide : ∀ i ∈ fRead.results, i = 10#5) i hi
    have same : readMem s.mem (RV32.read s.regs 10#5 + 0#32) 1 = readMem t.mem (RV32.read t.regs 10#5 + 0#32) 1 :=
      read_moved fun k hk => by
        obtain rfl : k = 0 := by omega
        exact alike.memory.bytes _ _ (.part (p := ⟨10#5, 0#32, 1, .read⟩) (by decide) (n := 0) (by decide))
          (not_inWord noWords _)
    show RV32.read (write s.regs 10#5 (Load.byteUnsigned.extend (readMem s.mem (RV32.read s.regs 10#5 + 0#32) 1)))
        10#5 = RV32.read (write t.regs 10#5 (Load.byteUnsigned.extend (readMem t.mem (RV32.read t.regs 10#5 + 0#32) 1)))
        10#5
    rw [same]
    simp [RV32.read, write]

/-- `int *get(int i) { return &x; }`: `get` gets a number in `a0` and returns an address in `a0`. -/
def fGet : Matchmark.Variables.Function := { f with args := [10#5], results := [10#5], addressResults := [10#5] }

theorem number_in_address_out : (address fGet).Equivalent := by
  refine ⟨⟨stack, stack, _, _, alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl
    (by decide)⟩, fun S T s t alike => ?_⟩
  have leftRun := (stops_plain (pc' := 0x1004#32) (.lui 10#5 0x9000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl : ((address fGet).leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_plain (pc' := 0x2004#32) (.lui 10#5 0xa000#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl : ((address fGet).rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun rfl rfl ⟨⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩,
    ⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩, ?_, fun i hi => ?_, alike.memory⟩
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [exec, RV32.read, write, other]
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [exec, RV32.read, write, other]
  · intro v hv kind
    simp only [address, claim, List.mem_singleton] at hv
    subst hv
    cases kind
  · obtain rfl := (by decide : ∀ i ∈ (address fGet).function.results, i = 10#5) i hi
    exact sameValue_address (SameAddress.base (x := x) (by decide) (by decide))

/-- `return NULL;` as an address: `li a0, 0; ret` on both sides -/
def null : Matchmark.Variables.Claim := claim fAddress [0x00000513#32, 0x00008067#32] [0x00000513#32, 0x00008067#32] [x]

/-- Address 0 is in no variable, so it is the same address on both sides, even where a stack begins at 0. -/
theorem null_returned : null.Equivalent := by
  refine ⟨⟨stack, stack, _, _, alike_of_zeros (by decide) (Claim.apart_of_bounds (by decide)) rfl (by decide) rfl
    (by decide)⟩, fun S T s t alike => ?_⟩
  have leftRun := (stops_plain (pc' := 0x1004#32) (.imm .add 10#5 0#5 0#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl : (null.leftSide s.regs).Stops (.at 0x1000#32 [] s) _)
  have rightRun := (stops_plain (pc' := 0x2004#32) (.imm .add 10#5 0#5 0#32) rfl rfl rfl rfl (fun _ => rfl) <|
    stops_ret rfl rfl rfl : (null.rightSide t.regs).Stops (.at 0x2000#32 [] t) _)
  refine .exit leftRun rightRun rfl rfl ⟨⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩,
    ⟨fun i hi _ => ?_, fun _ _ _ _ => rfl⟩, ?_, fun i hi => ?_, alike.memory⟩
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [exec, RV32.read, write, other]
  · have other := (by decide : ∀ i ∈ kept, i ≠ 10#5) i hi
    simp [exec, RV32.read, write, other]
  · intro v hv kind
    simp only [null, claim, List.mem_singleton] at hv
    subst hv
    cases kind
  · obtain rfl := (by decide : ∀ i ∈ null.function.results, i = 10#5) i hi
    have zero (r : Regs) : RV32.read (exec r (.imm .add 10#5 0#5 0#32)) 10#5 = 0#32 := by
      simp [exec, RV32.read, write]
      rfl
    show SameValue _ true (RV32.read (exec s.regs (.imm .add 10#5 0#5 0#32)) 10#5)
      (RV32.read (exec t.regs (.imm .add 10#5 0#5 0#32)) 10#5)
    rw [zero, zero]
    exact sameValue_address (.outside (by unfold Elsewhere; decide))

/-- `f` keeps 16 bytes of stack and returns an address. -/
def fFrame : Matchmark.Variables.Function := { fAddress with stack := 16 }

/-- The address of a local variable returned as an address: `addi a0, sp, -16; ret` on both sides -/
def frame : Matchmark.Variables.Claim := claim fFrame [0xff010513#32, 0x00008067#32] [0xff010513#32, 0x00008067#32] [x]

/-- A call with the stack pointer 256 bytes lower than in `start` -/
def lower : State :=
  ⟨fun i => if i = 1#5 then 0x100#32 else if i = 2#5 then 0x7e00#32 else 0#32, fun _ => 0#8⟩

/-- The two stacks can be at other places, so an address in the own stack is another number on each side. -/
theorem frame_not_equivalent : ¬ frame.Equivalent := by
  intro h
  have noWords : ∀ y ∈ frame.variables, y.words = [] := by decide
  have alike : frame.Alike frame.function stack stack ⟨start.regs, table []⟩ ⟨lower.regs, table []⟩ :=
    { left := by decide, right := by decide, apart := Claim.apart_of_bounds (by decide),
      registers := fun i hi => by
        rcases hi with hi | hi | rfl
        · exact (List.not_mem_nil hi).elim
        · exact (List.not_mem_nil hi).elim
        · show RV32.read start.regs 4#5 = RV32.read lower.regs 4#5
          decide
      gp := by show RV32.read start.regs 3#5 = RV32.read lower.regs 3#5; decide,
      memory := ⟨fun _ _ _ _ => rfl, fun y hy o ho => by rw [noWords y hy] at ho; cases ho⟩,
      shape := (Claim.apart_of_bounds (by decide)).shape }
  have leftRun := Side.stops_at_exit (side := frame.leftSide start.regs)
    (p := .at 0x1000#32 [] ⟨start.regs, table []⟩) 2 (target := 0x100#32) (by decide)
  have rightRun := Side.stops_at_exit (side := frame.rightSide lower.regs)
    (p := .at 0x2000#32 [] ⟨lower.regs, table []⟩) 2 (target := 0x100#32) (by decide)
  have apart : ∀ v w, SameAddress frame.variables v w → v = 0x7ef0#32 → w = 0x7df0#32 → False := by
    intro v w same left right
    cases same with
    | @«variable» z hz n hn =>
      simp only [frame, claim, List.mem_singleton] at hz
      subst hz
      simp only [x] at hn left
      obtain _ | _ | _ | _ | n := n
      all_goals first | omega | exact absurd left (by decide)
    | outside => exact absurd (left.symm.trans right) (by decide)
  cases h.sameResult _ _ _ _ alike with
  | call left => cases leftRun.unique left
  | exit left right _ _ answers =>
    cases leftRun.unique left
    cases rightRun.unique right
    exact apart _ _ (SameValue.address (answers.results 10#5 (by decide))) (by decide) (by decide)

/--
`*q = &x;`: `lui a5, 0x9; sw a5, 0(a0); ret` on the left and `lui a5, 0xa` on the right, where `q` points into a buffer
of the caller. Each byte of the stored word differs, but the word holds the same place in `x` on each side, and the
claim has no way to say that a word outside of the variables holds an address. So such a byte is no difference that
counts for `different`, and the answer is neither.
-/
theorem stored_in_buffer (m n : Mem) (q q' : Word) {k : Nat} (hk : k < 4)
    (outside : ¬ InVariable [x] (q + .ofNat 32 k)) :
    ¬ (InVariable [x] (q + .ofNat 32 k) ∨ ¬ UnmarkedAddress [x] (writeMem m q 0x9000#32 4)
      (writeMem n q' 0xa000#32 4) (q + .ofNat 32 k) (q' + .ofNat 32 k)) := by
  rintro (inside | counts)
  · exact outside inside
  · refine counts ⟨k, hk, ?_⟩
    rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel, Prove.read_write_four, Prove.read_write_four]
    exact ⟨by decide, .inr ⟨x, by decide, 0, by decide, by decide, by decide⟩⟩

end Tests.Variables
