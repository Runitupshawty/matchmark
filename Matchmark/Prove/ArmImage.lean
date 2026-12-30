/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Arm

/-!
# Arm code as RISC-V code that does the same

The search for proofs about RISC-V follows branches and loops. Arm code gets the same search through its *image*:
RISC-V code that does what the Arm code does. `returns_of_image` carries a run of the image back to a run of the
Arm code, so a proof about two images is one about the two pieces of Arm code.

The registers are those of `Sat/Arm.lean`: `r0` to `r14` are `x2` to `x16`, the flags are in `x17` to `x20`, and the
registers from `x21` on hold numbers on the way. `x31` holds a constant that is too long for one instruction. A
return puts its target into `x1`, leaves of each flag's register only the bit that is the flag, and ends with `ret`.

Every halfword of the code has a part of the image, in the same order. The part of a halfword that the Arm model
does not cover is a word that the RISC-V model does not decode. One more such word is at the end, for branches that
lead to no instruction.
-/

set_option autoImplicit false

namespace Matchmark.Prove.ArmImage

open RV32
open Armv6M (Condition Flag low)
open Sat.Arm (place flagPlace flagBit flagWord translate onlyFlags Like Ends)

/-! ## RISC-V words -/

/-- The fields `funct7` and `funct3` of an operation. -/
def fields : Op → BitVec 7 × BitVec 3
  | .add => (0#7, 0#3) | .sub => (0x20#7, 0#3) | .sll => (0#7, 1#3) | .slt => (0#7, 2#3) | .sltu => (0#7, 3#3)
  | .xor => (0#7, 4#3) | .srl => (0#7, 5#3) | .sra => (0x20#7, 5#3) | .or => (0#7, 6#3) | .and => (0#7, 7#3)
  | .mul => (1#7, 0#3) | .mulh => (1#7, 1#3) | .mulhsu => (1#7, 2#3) | .mulhu => (1#7, 3#3)
  | .div => (1#7, 4#3) | .divu => (1#7, 5#3) | .rem => (1#7, 6#3) | .remu => (1#7, 7#3)

/--
The word for an instruction. It means the instruction only if every constant fits into its bits, which `encodes`
checks.
-/
def encode : Instr → Word
  | .reg op d a b => (fields op).1 ++ b ++ a ++ (fields op).2 ++ d ++ 0x33#7
  | .imm op d a v =>
    let upper : BitVec 12 := match op with
      | .sll | .srl | .sra => (fields op).1 ++ v.extractLsb' 0 5
      | _ => v.extractLsb' 0 12
    upper ++ a ++ (fields op).2 ++ d ++ 0x13#7
  | .lui d v => v.extractLsb' 12 20 ++ d ++ 0x37#7
  | .branch c a b offset =>
    let condition : BitVec 3 := match c with
      | .eq => 0#3 | .ne => 1#3 | .lt => 4#3 | .ge => 5#3 | .ltu => 6#3 | .geu => 7#3
    offset.extractLsb' 12 1 ++ offset.extractLsb' 5 6 ++ b ++ a ++ condition ++ offset.extractLsb' 1 4 ++
      offset.extractLsb' 11 1 ++ 0x63#7
  | .jump offset => offset.extractLsb' 20 1 ++ offset.extractLsb' 1 10 ++ offset.extractLsb' 11 1 ++
      offset.extractLsb' 12 8 ++ 0#5 ++ 0x6f#7
  | .load op d a offset =>
    let size : BitVec 3 := match op with
      | .byte => 0#3 | .half => 1#3 | .word => 2#3 | .byteUnsigned => 4#3 | .halfUnsigned => 5#3
    offset.extractLsb' 0 12 ++ a ++ size ++ d ++ 0x03#7
  | .store op a b offset =>
    let size : BitVec 3 := match op with
      | .byte => 0#3 | .half => 1#3 | .word => 2#3
    offset.extractLsb' 5 7 ++ b ++ a ++ size ++ offset.extractLsb' 0 5 ++ 0x23#7
  | .ret => 0x00008067#32

/-- One line of an image: an instruction, or a place where the image must not go on. -/
abbrev Line := Option Instr

/-- The word for a line. The RISC-V model does not decode zero. -/
def Line.word : Line → Word
  | some i => encode i
  | none => 0#32

/-- Whether the word for a line means the line. -/
def Line.encodes : Line → Bool
  | some i => decode (encode i) == some i
  | none => true

/-! ## Constants that are too long for one instruction -/

/-- The register for such a constant. -/
def scratch : Reg := 31#5

/-- The part of a number that one instruction can add. -/
def lower (v : Word) : Word := (v.extractLsb' 0 12).signExtend 32

/-- Puts a number into a register. -/
def constant (d : Reg) (v : Word) : List Instr :=
  if lower v = v then [.imm .add d 0#5 v]
  else if lower v = 0#32 then [.lui d v]
  else [.lui d (v - lower v), .imm .add d d (lower v)]

/-- A calculation as instructions that have a word. -/
def expand : Instr → List Instr
  | .lui d v => constant d v
  | .imm op d a v => if lower v = v then [.imm op d a v] else constant scratch v ++ [.reg op d a scratch]
  | i => [i]

/-! ## The parts of an image -/

/--
What decides whether a branch is taken: calculations, a register, and what its highest bit is if the condition holds.
-/
def test : Condition → List Instr × Reg × Bool
  | .eq => ([.imm .sll 21#5 18#5 31#32], 21#5, true)
  | .ne => ([.imm .sll 21#5 18#5 31#32], 21#5, false)
  | .cs => ([], 19#5, true)
  | .cc => ([], 19#5, false)
  | .mi => ([], 17#5, true)
  | .pl => ([], 17#5, false)
  | .vs => ([], 20#5, true)
  | .vc => ([], 20#5, false)
  | .hi => ([.imm .sll 21#5 18#5 31#32, .imm .xor 21#5 21#5 0xffffffff#32, .reg .and 21#5 21#5 19#5], 21#5, true)
  | .ls => ([.imm .sll 21#5 18#5 31#32, .imm .xor 21#5 21#5 0xffffffff#32, .reg .and 21#5 21#5 19#5], 21#5, false)
  | .lt => ([.reg .xor 21#5 17#5 20#5], 21#5, true)
  | .ge => ([.reg .xor 21#5 17#5 20#5], 21#5, false)
  | .le => ([.imm .sll 21#5 18#5 31#32, .reg .xor 22#5 17#5 20#5, .reg .or 21#5 21#5 22#5], 21#5, true)
  | .gt => ([.imm .sll 21#5 18#5 31#32, .reg .xor 22#5 17#5 20#5, .reg .or 21#5 21#5 22#5], 21#5, false)

/-- What is after the calculations of a part. Places are halfwords of the Arm code. -/
inductive Last
  /-- the next part -/
  | next
  /-- a line that the model does not cover -/
  | nothing
  | ret
  /-- a jump to a place, or to no instruction -/
  | jump (goal : Option Nat)
  /-- a jump that is left out if the highest bit of this register is `skip` -/
  | branch (reg : Reg) (skip : Bool) (goal : Option Nat)

/-- How many lines it takes. -/
def Last.size : Last → Nat
  | .next => 0
  | .nothing | .ret | .jump _ => 1
  | .branch .. => 2

/-- What the image has for one halfword of the Arm code. -/
structure Part where
  body : List Instr
  last : Last

def Part.size (p : Part) : Nat := p.body.length + p.last.size

/-- The part for the halfword at `index`. -/
def part (code : List (BitVec 16)) (aligned : Bool) (index : Nat) : Part :=
  match code[index]?.bind Armv6M.decode with
  | none => ⟨[], .nothing⟩
  | some (.bx m) => ⟨onlyFlags.flatMap expand ++ [.reg .or 1#5 (place m) 0#5], .ret⟩
  | some (.branch c offset) =>
    ⟨(test c).1.flatMap expand,
      .branch (test c).2.1 (!(test c).2.2) (Armv6M.target code index offset.toInt)⟩
  | some (.jump offset) => ⟨[], .jump (Armv6M.target code index offset.toInt)⟩
  | some (.ldrPc t offset) =>
    match if aligned then Armv6M.literal code index offset else none with
    | some v => ⟨constant (place (low t)) v, .next⟩
    | none => ⟨[], .nothing⟩
  | some .nop => ⟨[.imm .add 0#5 0#5 0#32], .next⟩
  | some i => ⟨(translate true i).flatMap expand, .next⟩

/-- The line at which the part for halfword `k` begins. -/
def lineOf (parts : List Part) (k : Nat) : Nat := ((parts.take k).map Part.size).sum

/-- The offset that leads from one line to another. -/
def distance (origin goal : Nat) : Word := .ofInt 32 (4 * (goal : Int) - 4 * (origin : Int))

/-- A jump that is in line `origin`. If the goal is no instruction, it goes to the last line. -/
def jumpLine (parts : List Part) (origin : Nat) (goal : Option Nat) : Line :=
  some (.jump (distance origin (lineOf parts (goal.getD parts.length))))

/-- The lines for the end of a part, from line `origin` on. -/
def Last.lines (parts : List Part) (origin : Nat) : Last → List Line
  | .next => []
  | .nothing => [none]
  | .ret => [some .ret]
  | .jump goal => [jumpLine parts origin goal]
  | .branch reg skip goal =>
    [some (.branch (if skip then .lt else .ge) reg 0#5 8#32), jumpLine parts (origin + 1) goal]

/-- The lines for the parts in `rest`, which begin at line `origin`, and the last line. -/
def linesFrom (parts : List Part) : Nat → List Part → List Line
  | _, [] => [none]
  | origin, p :: rest =>
    p.body.map some ++ (p.last.lines parts (origin + p.body.length) ++ linesFrom parts (origin + p.size) rest)

/-- RISC-V code that does what some Arm code does. -/
structure Image where
  code : List Encoded
  /-- For each halfword of the Arm code the instruction of `code` at which its part begins, if the model covers it. -/
  places : List (Option Nat)

/-- The parts of the image of Arm code. -/
def parts (code : List (BitVec 16)) (aligned : Bool) : List Part :=
  (List.range code.length).map (part code aligned)

/-- The lines of the image of Arm code. -/
def lines (code : List (BitVec 16)) (aligned : Bool) : List Line :=
  linesFrom (parts code aligned) 0 (parts code aligned)

/--
The image of Arm code, which begins at a multiple of four if it is `aligned`. `none` means that it is too long or
that an instruction in it has no word.
-/
def image (code : List (BitVec 16)) (aligned : Bool) : Option Image :=
  let parts := parts code aligned
  let lines := linesFrom parts 0 parts
  if lines.all Line.encodes && decide (lines.length < 2 ^ 20) then
    some ⟨lines.map fun line => .word line.word, (List.range parts.length).map fun k =>
      match parts[k]?.map Part.last with
      | none | some .nothing => none
      | _ => some (lineOf parts k)⟩
  else none

/-! ## Why the calculations are right -/

/-- The registers hold the same, except for `scratch`. -/
def Same (r r' : Regs) : Prop := ∀ j, j ≠ scratch → read r j = read r' j

/-- Whether an instruction only calculates and leaves `scratch` alone. -/
def plain : Instr → Bool
  | .reg _ d a b => d != scratch && a != scratch && b != scratch
  | .imm _ d a _ => d != scratch && a != scratch
  | .lui d _ => d != scratch
  | _ => false

/-- Whether an instruction only calculates. -/
def calculates : Instr → Bool
  | .reg .. | .imm .. | .lui .. => true
  | _ => false

theorem read_write (r : Regs) (i j : Reg) (v : Word) :
    read (write r i v) j = if j = 0#5 then 0#32 else if j = i then v else read r j :=
  Sat.Arm.read_write r i j v

theorem constant_read (r : Regs) (d : Reg) (v : Word) (j : Reg) :
    read ((constant d v).foldl exec r) j = if j = 0#5 then 0#32 else if j = d then v else read r j := by
  unfold constant
  split
  · simp only [List.foldl_cons, List.foldl_nil, exec, read_write, Op.eval, Sat.Arm.read_zero, BitVec.zero_add]
  · split
    · simp only [List.foldl_cons, List.foldl_nil, exec, read_write]
    · simp only [List.foldl_cons, List.foldl_nil, exec, read_write, Op.eval]
      by_cases h0 : j = 0#5
      · simp only [h0, ↓reduceIte]
      · by_cases hd : j = d
        · subst hd
          simp only [h0, ↓reduceIte, BitVec.sub_add_cancel]
        · simp only [h0, hd, ↓reduceIte]

theorem expand_same {r r' : Regs} {i : Instr} (h : plain i = true) (same : Same r r') :
    Same ((expand i).foldl exec r) (exec r' i) := by
  intro j hj
  cases i with
  | reg op d a b =>
    simp only [plain, Bool.and_eq_true, bne_iff_ne] at h
    simp only [expand, List.foldl_cons, List.foldl_nil, exec, read_write, same a h.1.2, same b h.2, same j hj]
  | lui d v => simp only [expand, constant_read, exec, read_write, same j hj]
  | imm op d a v =>
    simp only [plain, Bool.and_eq_true, bne_iff_ne] at h
    unfold expand
    split
    · simp only [List.foldl_cons, List.foldl_nil, exec, read_write, same a h.2, same j hj]
    · have zero : (scratch = 0#5) = False := by decide
      have at_a : read ((constant scratch v).foldl exec r) a = read r' a := by
        rw [constant_read, ite_eq_right h.2, ← same a h.2]
        split
        · rename_i ha
          rw [ha, Sat.Arm.read_zero]
        · rfl
      have at_j : read ((constant scratch v).foldl exec r) j = read r' j := by
        rw [constant_read, ite_eq_right hj, ← same j hj]
        split
        · rename_i ha
          rw [ha, Sat.Arm.read_zero]
        · rfl
      have at_v : read ((constant scratch v).foldl exec r) scratch = v := by
        rw [constant_read]
        simp only [zero, ↓reduceIte]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, exec, read_write, at_a, at_j, at_v]
  | _ => cases h

theorem expands_same {is : List Instr} (h : is.all plain = true) {r r' : Regs} (same : Same r r') :
    Same ((is.flatMap expand).foldl exec r) (is.foldl exec r') := by
  induction is generalizing r r' with
  | nil => exact same
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    exact ih h.2 (expand_same h.1 same)

theorem place_ne_scratch (i : Armv6M.Reg) : place i ≠ scratch := by
  revert i; decide +kernel

theorem flagPlace_ne_scratch (f : Flag) : flagPlace f ≠ scratch := by
  cases f <;> decide

theorem Same.like {flags : Bool} {r r' : Regs} {a : Armv6M.State} (same : Same r r') (like : Like flags r' a) :
    Like flags r a :=
  ⟨fun i => (same _ (place_ne_scratch i)).trans (like.regs i),
    fun h f => (same _ (flagPlace_ne_scratch f)) ▸ like.flag h f⟩

theorem Same.ends {flags : Bool} {r r' : Regs} {a : Armv6M.State} (same : Same r r') (ends : Ends flags r' a) :
    Ends flags r a :=
  ⟨fun i => (same _ (place_ne_scratch i)).trans (ends.regs i),
    fun h f => (same _ (flagPlace_ne_scratch f)) ▸ ends.flag h f⟩

theorem place_plain (i : Armv6M.Reg) : (place i != scratch) = true := bne_iff_ne.2 (place_ne_scratch i)

theorem translate_plain (i : Armv6M.Instr) : (translate true i).all plain = true := by
  cases i
  case bytes op d m => cases op <;> simp only [translate, Sat.Arm.byteCalculations, List.all_cons, List.all_nil,
    plain, place_plain, Bool.and_true, Bool.true_and] <;> decide
  case lslsConst d m n | lsrsConst d m n =>
    simp only [translate, ↓reduceIte]
    split <;> simp only [Sat.Arm.signAndZero, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      plain, place_plain, Bool.and_true, Bool.true_and] <;> decide
  case mov d m | add d m =>
    simp only [translate, Sat.Arm.alignSp]
    split <;> simp only [List.all_cons, List.all_nil, plain, place_plain, Bool.and_true, Bool.true_and] <;> decide
  all_goals
    simp only [translate, ↓reduceIte, Sat.Arm.signAndZero, Sat.Arm.carryAndOverflow, List.cons_append,
      List.nil_append, List.all_cons, List.all_nil, plain, place_plain, Bool.and_true, Bool.true_and] <;> decide

theorem constant_calculates (d : Reg) (v : Word) : (constant d v).all calculates = true := by
  unfold constant
  split
  · rfl
  · split <;> rfl

theorem expand_calculates {i : Instr} (h : plain i = true) : (expand i).all calculates = true := by
  cases i with
  | reg | lui => first | rfl | exact constant_calculates ..
  | imm op d a v =>
    simp only [expand]
    split
    · rfl
    · rw [List.all_append, constant_calculates]; rfl
  | _ => cases h

theorem expands_calculate {is : List Instr} (h : is.all plain = true) :
    (is.flatMap expand).all calculates = true := by
  rw [List.all_flatMap, List.all_eq_true]
  exact fun i hi => expand_calculates (List.all_eq_true.1 h i hi)

/-! ## Why a branch goes the right way -/

theorem highest_bit (v : Word) : v.slt 0#32 = v.getLsbD 31 := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_getLsbD_last]

theorem test_plain (c : Condition) : (test c).1.all plain = true := by
  cases c <;> decide

/-- After its calculations the test says whether the condition holds, and the Arm registers and flags are the same. -/
theorem test_like {r : Regs} {a : Armv6M.State} (h : Like true r a) (c : Condition) :
    Like true ((test c).1.foldl exec r) a ∧
      (read ((test c).1.foldl exec r) (test c).2.1).getLsbD 31 = (c.holds a.flags == (test c).2.2) := by
  have n : (read r 17#5).getLsbD 31 = a.flags.n := h.flag rfl .n
  have z : (read r 18#5).getLsbD 0 = a.flags.z := h.flag rfl .z
  have cc : (read r 19#5).getLsbD 31 = a.flags.c := h.flag rfl .c
  have v : (read r 20#5).getLsbD 31 = a.flags.v := h.flag rfl .v
  have up (x : Word) : (x <<< (31#32 &&& 31#32)).getLsbD 31 = x.getLsbD 0 := by
    simp [BitVec.shiftLeft_eq']
  refine ⟨⟨fun i => ?_, fun _ f => ?_⟩, ?_⟩
  · rw [← h.regs i]
    cases c <;> simp only [test] <;> calculate
  · rw [← h.flag rfl f]
    cases c <;> cases f <;> simp only [test, flagPlace] <;> calculate
  · cases c <;> simp only [test] <;> calculate <;>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, up, n, z, cc, v,
        Sat.Arm.getLsbD_ones, Condition.holds] <;>
      cases a.flags.n <;> cases a.flags.z <;> cases a.flags.c <;> cases a.flags.v <;> rfl

/-! ## Where the parts are -/

theorem lineOf_succ {parts : List Part} {k : Nat} {p : Part} (h : parts[k]? = some p) :
    lineOf parts (k + 1) = lineOf parts k + p.size := by
  simp [lineOf, List.take_add_one, h]

theorem Last.lines_length (parts : List Part) (origin : Nat) (last : Last) :
    (last.lines parts origin).length = last.size := by
  cases last <;> rfl

theorem linesFrom_length (parts : List Part) (origin : Nat) (rest : List Part) :
    (linesFrom parts origin rest).length = lineOf rest rest.length + 1 := by
  induction rest generalizing origin with
  | nil => rfl
  | cons p rest ih =>
    simp only [linesFrom, List.length_append, List.length_map, Last.lines_length, ih]
    simp only [lineOf, List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons, Part.size]
    omega

theorem linesFrom_drop (parts : List Part) (origin : Nat) (rest : List Part) (k : Nat) (hk : k ≤ rest.length) :
    (linesFrom parts origin rest).drop (lineOf rest k) = linesFrom parts (origin + lineOf rest k) (rest.drop k) := by
  induction rest generalizing origin k with
  | nil =>
    cases Nat.le_zero.1 hk
    rfl
  | cons p rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have size : lineOf (p :: rest) (k + 1) = p.size + lineOf rest k := by
        simp only [lineOf, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [size, ← List.drop_drop, List.drop_succ_cons, ← Nat.add_assoc,
        ← ih (origin + p.size) k (Nat.le_of_succ_le_succ hk)]
      congr 1
      simp only [linesFrom]
      rw [← List.append_assoc]
      refine List.drop_left' ?_
      simp only [List.length_append, List.length_map, Last.lines_length, Part.size]

theorem lineOf_le (parts : List Part) {j k : Nat} (h : j ≤ k) : lineOf parts j ≤ lineOf parts k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    refine Nat.le_trans ih ?_
    simp only [lineOf, List.take_add_one, List.map_append, List.sum_append]
    exact Nat.le_add_right ..

/-! ## Why a run of the image is one of the Arm code -/

/-- `Returns` with the number of steps before the `ret`. -/
inductive ReturnsIn (code : List Encoded) (memory : List Region) (e : Exit) : Nat → Nat → State → Prop
  | ret {index : Nat} {s : State} (h : step code memory index s = some (.exit e)) :
      ReturnsIn code memory e 0 index s
  | step {n index next : Nat} {s s' : State} (h : step code memory index s = some (.at next s'))
      (rest : ReturnsIn code memory e n next s') : ReturnsIn code memory e (n + 1) index s

theorem returnsIn_of_returns {code : List Encoded} {memory : List Region} {e : Exit} {index : Nat} {s : State}
    (h : Returns code memory e index s) : ∃ n, ReturnsIn code memory e n index s := by
  induction h with
  | ret h => exact ⟨0, .ret h⟩
  | step h _ ih =>
    obtain ⟨n, run⟩ := ih
    exact ⟨n + 1, .step h run⟩

section
variable {code : List Encoded} {memory : List Region} {e : Exit} {n index : Nat} {s : State}

theorem ReturnsIn.not_stuck (run : ReturnsIn code memory e n index s) :
    code[index]?.bind Encoded.decode ≠ none := by
  intro h
  cases run <;> rename_i hs <;> simp only [RV32.step, h] at hs <;> cases hs

/-- The rest of a run after a step that goes on. -/
theorem ReturnsIn.next {next : Nat} {s' : State} (run : ReturnsIn code memory e n index s)
    (h : RV32.step code memory index s = some (.at next s')) : ∃ m, n = m + 1 ∧ ReturnsIn code memory e m next s' := by
  cases run with
  | ret hs => rw [h] at hs; cases hs
  | step hs rest => rw [h] at hs; cases hs; exact ⟨_, rfl, rest⟩

/-- How a run ends at a `ret`. -/
theorem ReturnsIn.at_ret (run : ReturnsIn code memory e n index s)
    (h : code[index]?.bind Encoded.decode = some .ret) : e = ⟨read s.regs 1#5 &&& 0xfffffffe#32, s.regs, s.mem⟩ := by
  cases run with
  | ret hs => simp only [RV32.step, h, Option.some.injEq, Next.exit.injEq] at hs; exact hs.symm
  | step hs _ => simp only [RV32.step, h, Option.some.injEq, reduceCtorEq] at hs

/-- The rest of a run after calculations. -/
theorem ReturnsIn.after {is : List Instr} (run : ReturnsIn code memory e n index s)
    (calculate : is.all calculates = true)
    (there : ∀ j, j < is.length → code[index + j]?.bind Encoded.decode = is[j]?) :
    ∃ m, n = m + is.length ∧ ReturnsIn code memory e m (index + is.length) ⟨is.foldl exec s.regs, s.mem⟩ := by
  induction is generalizing n index s with
  | nil => exact ⟨n, rfl, run⟩
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at calculate
    have here := there 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at here
    have go : RV32.step code memory index s = some (.at (index + 1) ⟨exec s.regs i, s.mem⟩) := by
      cases i <;> first | (simp only [RV32.step, here]; done) | cases calculate.1
    obtain ⟨m, rfl, more⟩ := run.next go
    obtain ⟨m, rfl, last⟩ := ih more calculate.2 fun j hj => by
      have := there (j + 1) (by simpa using hj)
      rwa [Nat.add_comm j 1, ← Nat.add_assoc, Nat.add_comm 1 j, List.getElem?_cons_succ] at this
    refine ⟨m, by simp only [List.length_cons]; omega, ?_⟩
    rwa [List.length_cons, Nat.add_comm rest.length 1, ← Nat.add_assoc, List.foldl_cons]
end

theorem startingAt_words (words : List Word) (k : Nat) (h : k < words.length) :
    startingAt (words.map Encoded.word) (4 * k) = some k := by
  induction words generalizing k with
  | nil => cases h
  | cons w rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.map_cons, show 4 * (k + 1) = (4 * k + 3) + 1 by omega, startingAt.eq_3 _ _ _ (Nat.succ_ne_zero _)]
      simp only [Encoded.size, show ¬ 4 * k + 3 + 1 < 4 by omega, ↓reduceIte,
        show 4 * k + 3 + 1 - 4 = 4 * k by omega]
      rw [ih k (Nat.lt_of_succ_lt_succ h)]
      rfl

theorem target_words (words : List Word) {origin goal : Nat} (ho : origin < words.length)
    (hg : goal < words.length) (short : words.length < 2 ^ 20) :
    target (words.map Encoded.word) origin (distance origin goal) = some goal := by
  have bytes : (((words.map Encoded.word).take origin).map Encoded.size).sum = 4 * origin := by
    have (l : List Word) : ((l.map Encoded.word).map Encoded.size).sum = 4 * l.length := by
      induction l with
      | nil => rfl
      | cons w l ih => simp only [List.map_cons, List.sum_cons, ih, Encoded.size, List.length_cons]; omega
    rw [← List.map_take, this, List.length_take, Nat.min_eq_left (Nat.le_of_lt ho)]
  have offset : (distance origin goal).toInt = 4 * (goal : Int) - 4 * (origin : Int) := by
    unfold distance
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  unfold target
  simp only [bytes, offset]
  rw [show ((4 * origin : Nat) : Int) + (4 * (goal : Int) - 4 * (origin : Int)) = ((4 * goal : Nat) : Int) by omega,
    ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast, startingAt_words words goal hg]

theorem body_ne_nil {i : Armv6M.Instr} (nop : i ≠ .nop) (load : ∀ t offset, i ≠ .ldrPc t offset)
    (branch : ∀ c offset, i ≠ .branch c offset) (jump : ∀ offset, i ≠ .jump offset) (bx : ∀ m, i ≠ .bx m) :
    0 < ((translate true i).flatMap expand).length := by
  have one (i : Instr) : 0 < (expand i).length := by
    have (d : Reg) (v : Word) : 0 < (constant d v).length := by
      unfold constant
      split
      · exact Nat.succ_pos _
      · split <;> exact Nat.succ_pos _
    cases i <;> simp only [expand]
    case lui d v => exact this d v
    case imm op d a v =>
      split
      · exact Nat.succ_pos _
      · simp
    all_goals exact Nat.succ_pos _
  have some_first (first : Instr) (rest : List Instr) : 0 < ((first :: rest).flatMap expand).length := by
    rw [List.flatMap_cons, List.length_append]
    exact Nat.add_pos_left (one first) _
  cases i
  case bytes op d m => cases op <;> exact some_first ..
  case nop => exact absurd rfl nop
  case ldrPc t offset => exact absurd rfl (load t offset)
  case branch c offset => exact absurd rfl (branch c offset)
  case jump offset => exact absurd rfl (jump offset)
  case bx m => exact absurd rfl (bx m)
  all_goals exact some_first ..

/-- What each line of an image means, and that it is not too long for its jumps. -/
theorem image_lines {code : List (BitVec 16)} {aligned : Bool} {img : Image} (h : image code aligned = some img) :
    img.code = (lines code aligned).map (fun line => .word line.word) ∧ (lines code aligned).length < 2 ^ 20 ∧
      ∀ j : Nat, img.code[j]?.bind Encoded.decode = (lines code aligned)[j]?.join := by
  unfold image at h
  simp only at h
  split at h
  case isFalse => cases h
  rename_i ok
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨rfl, ok.2, fun j => ?_⟩
  show (List.map _ (lines code aligned))[j]?.bind _ = _
  rw [List.getElem?_map]
  cases hj : (lines code aligned)[j]? with
  | none => rfl
  | some line =>
    have := List.all_eq_true.1 ok.1 line (List.mem_of_getElem? hj)
    cases line with
    | none => show decode 0#32 = none; decide
    | some i => exact beq_iff_eq.1 this

/-- A run of the image from the part for halfword `k` on is a run of the Arm code from there on. -/
theorem returns_of_part {code : List (BitVec 16)} {aligned : Bool} {img : Image} {memory : List Region} {e : Exit}
    (h : image code aligned = some img) (odd : (read e.regs 1#5).getLsbD 0 = true) (n k : Nat) (s : State)
    (a : Armv6M.State) (hk : k ≤ code.length) (like : Like true s.regs a)
    (run : ReturnsIn img.code memory e n (lineOf (parts code aligned) k) s) :
    ∃ a', Armv6M.Returns code aligned ⟨e.target, a'⟩ k a ∧ Ends true e.regs a' ∧ e.mem = s.mem := by
  induction n using Nat.strongRecOn generalizing k s a with | ind n ih =>
  obtain ⟨hcode, short, means⟩ := image_lines h
  have count : (parts code aligned).length = code.length := by simp [parts]
  have total : (lines code aligned).length = lineOf (parts code aligned) code.length + 1 := by
    rw [lines, linesFrom_length, count]
  have rest := linesFrom_drop (parts code aligned) 0 (parts code aligned) k (count ▸ hk)
  rw [Nat.zero_add] at rest
  -- what is in the line that is `j` lines after the start of the part
  have line (j : Nat) : img.code[lineOf (parts code aligned) k + j]?.bind Encoded.decode =
      (linesFrom (parts code aligned) (lineOf (parts code aligned) k) ((parts code aligned).drop k))[j]?.join := by
    rw [means, ← rest, List.getElem?_drop]
    rfl
  -- the last line is none that the model covers
  have stop {n : Nat} {s : State} :
      ¬ ReturnsIn img.code memory e n (lineOf (parts code aligned) code.length) s := by
    refine fun run => run.not_stuck ?_
    have := linesFrom_drop (parts code aligned) 0 (parts code aligned) code.length (Nat.le_of_eq count.symm)
    rw [means, ← Nat.add_zero (lineOf ..), ← List.getElem?_drop]
    unfold lines
    rw [this, List.drop_eq_nil_of_le (Nat.le_of_eq count)]
    rfl
  rcases Nat.lt_or_eq_of_le hk with hk' | rfl
  case inr => exact absurd run stop
  have here : (parts code aligned)[k]? = some (part code aligned k) := by
    simp [parts, hk']
  have dropped : (parts code aligned).drop k = part code aligned k :: (parts code aligned).drop (k + 1) := by
    obtain ⟨hlt, eq⟩ := List.getElem?_eq_some_iff.1 here
    rw [List.drop_eq_getElem_cons hlt, eq]
  have after := lineOf_succ here
  rw [dropped, linesFrom] at line
  -- a jump goes to the part for its goal
  have jumps {goal : Option Nat} {j n : Nat} {s : State} (inside : ∀ t, goal = some t → t < code.length)
      (hj : lineOf (parts code aligned) k + j < (lines code aligned).length)
      (there : img.code[lineOf (parts code aligned) k + j]?.bind Encoded.decode =
        jumpLine (parts code aligned) (lineOf (parts code aligned) k + j) goal)
      (run : ReturnsIn img.code memory e n (lineOf (parts code aligned) k + j) s) :
      ∃ m t, n = m + 1 ∧ goal = some t ∧ ReturnsIn img.code memory e m (lineOf (parts code aligned) t) s := by
    have bound : lineOf (parts code aligned) (goal.getD (parts code aligned).length) <
        (lines code aligned).length := by
      rw [total]
      refine Nat.lt_succ_of_le (lineOf_le _ ?_)
      cases goal with
      | none => exact Nat.le_of_eq count
      | some t => exact Nat.le_of_lt (inside t rfl)
    have goes := target_words ((lines code aligned).map Line.word) (by simpa using hj) (by simpa using bound)
      (by simpa using short)
    rw [List.map_map, show (Encoded.word ∘ Line.word) = fun line => .word line.word from rfl, ← hcode] at goes
    obtain ⟨m, hm, more⟩ := run.next (next := lineOf (parts code aligned) (goal.getD (parts code aligned).length))
      (s' := s) (by simp only [RV32.step, there, jumpLine, goes, Option.map_some])
    cases goal with
    | none => exact absurd (count ▸ more) stop
    | some t => exact ⟨m, t, hm, rfl, more⟩
  have inside {offset : Int} (t : Nat) (h : Armv6M.target code k offset = some t) : t < code.length := by
    unfold Armv6M.target at h
    simp only at h
    split at h
    · rename_i ok
      cases h
      exact ok.2.1
    · cases h
  generalize hp : part code aligned k = p at after line
  -- the calculations of the part, and what comes after them
  have over (calculate : p.body.all calculates = true) := run.after calculate fun j hj => by
    rw [line, List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  have ends (j : Nat) (hj : j < p.last.size) :
      img.code[lineOf (parts code aligned) k + p.body.length + j]?.bind Encoded.decode =
        (p.last.lines (parts code aligned) (lineOf (parts code aligned) k + p.body.length))[j]?.join := by
    rw [Nat.add_assoc, line, List.getElem?_append_right (by simp), List.getElem?_append_left
      (by simpa [Last.lines_length] using hj)]
    simp
  have small : lineOf (parts code aligned) (k + 1) < (lines code aligned).length := by
    rw [total]
    exact Nat.lt_succ_of_le (lineOf_le _ hk')
  unfold part at hp
  split at hp
  -- the Arm model does not cover the halfword
  case h_1 =>
    subst hp
    exact absurd (ends 0 (by decide)) run.not_stuck
  -- a return
  case h_2 m hw =>
    subst hp
    have plain : onlyFlags.all plain = true := by decide
    obtain ⟨n, -, run⟩ := over (by rw [List.all_append, expands_calculate plain]; rfl)
    have now := ends 0 (Nat.succ_pos _)
    have masked := (expands_same plain (r := s.regs) (fun _ _ => rfl)).ends (Sat.Arm.onlyFlags_ends like)
    rw [List.foldl_append] at run
    generalize (onlyFlags.flatMap expand).foldl exec s.regs = r at masked run
    have done : Ends true (exec r (.reg .or 1#5 (place m) 0#5)) a := by
      refine ⟨fun i => ?_, fun hf f => ?_⟩
      · have : place i ≠ 1#5 := by revert i; decide +kernel
        rw [← masked.regs i]
        simp only [exec, read_write, this, Sat.Arm.place_ne_zero, ↓reduceIte]
      · rw [← masked.flag hf f]
        cases f <;> simp only [exec, read_write, flagPlace, BitVec.reduceEq, ↓reduceIte]
    have address : read (exec r (.reg .or 1#5 (place m) 0#5)) 1#5 = a.regs m := by
      simp only [exec, read_write, BitVec.reduceEq, ↓reduceIte, Op.eval, Sat.Arm.read_zero, BitVec.or_zero,
        masked.regs]
    cases run.at_ret now
    simp only [List.foldl_cons, List.foldl_nil] at odd ⊢
    rw [address] at odd ⊢
    exact ⟨a, .ret (by simp only [Armv6M.step, hw, odd, ↓reduceIte]), done, trivial⟩
  -- a branch
  case h_3 c offset hw =>
    subst hp
    obtain ⟨n, rfl, ran⟩ := over (expands_calculate (test_plain c))
    have ⟨same, bit⟩ := test_like like c
    have expanded := expands_same (test_plain c) (r := s.regs) (fun _ _ => rfl)
    have like := expanded.like same
    rw [← expanded _ (by cases c <;> decide)] at bit
    simp only at ran
    generalize ((test c).1.flatMap expand).foldl exec s.regs = r at like bit ran
    have now := ends 0 (Nat.succ_pos _)
    simp only [Nat.add_zero, Last.lines, List.getElem?_cons_zero, Option.join_some] at now
    have taken : (if (!(test c).2.2) = true then Branch.lt else Branch.ge).eval (read r (test c).2.1) (read r 0#5) =
        !c.holds a.flags := by
      cases h : (test c).2.2 <;> rw [h] at bit <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Branch.eval, Sat.Arm.read_zero,
          highest_bit, bit] <;> cases c.holds a.flags <;> rfl
    have size : (⟨(test c).1.flatMap expand, .branch (test c).2.1 (!(test c).2.2)
        (Armv6M.target code k offset.toInt)⟩ : Part).size = ((test c).1.flatMap expand).length + 2 := rfl
    rw [size, ← Nat.add_assoc] at after
    cases holds : c.holds a.flags with
    | false =>
      have eight : 8#32 = distance (lineOf (parts code aligned) k + ((test c).1.flatMap expand).length)
          (lineOf (parts code aligned) (k + 1)) := by
        unfold distance
        rw [after, show 4 * ((lineOf (parts code aligned) k + ((test c).1.flatMap expand).length + 2 : Nat) : Int) -
          4 * ((lineOf (parts code aligned) k + ((test c).1.flatMap expand).length : Nat) : Int) = 8 by omega]
        rfl
      have goes := target_words ((lines code aligned).map Line.word)
        (origin := lineOf (parts code aligned) k + ((test c).1.flatMap expand).length)
        (goal := lineOf (parts code aligned) (k + 1)) (by rw [List.length_map]; omega) (by simpa using small)
        (by simpa using short)
      rw [List.map_map, show (Encoded.word ∘ Line.word) = fun line => .word line.word from rfl, ← hcode,
        ← eight] at goes
      obtain ⟨m, rfl, more⟩ := ran.next (next := lineOf (parts code aligned) (k + 1)) (s' := ⟨r, s.mem⟩) (by
        simp only [RV32.step, now, taken, holds, Bool.not_false, ↓reduceIte, goes, Option.map_some])
      obtain ⟨a', runs, rest⟩ := ih m (by omega) (k + 1) _ a hk' like more
      exact ⟨a', .step (by simp only [Armv6M.step, hw, holds, Bool.false_eq_true, ↓reduceIte]) runs, rest⟩
    | true =>
      obtain ⟨m, rfl, more⟩ := ran.next (next := lineOf (parts code aligned) k + ((test c).1.flatMap expand).length + 1)
        (s' := ⟨r, s.mem⟩) (by
          simp only [RV32.step, now, taken, holds, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
      rw [Nat.add_assoc] at more
      obtain ⟨m, t, rfl, goal, more⟩ := jumps inside (by omega) (by
        rw [← Nat.add_assoc]
        exact ends 1 (Nat.lt_succ_self _)) more
      obtain ⟨a', runs, rest⟩ := ih m (by omega) t _ a (Nat.le_of_lt (inside t goal)) like more
      exact ⟨a', .step (by simp only [Armv6M.step, hw, holds, ↓reduceIte, goal, Option.map_some]) runs, rest⟩
  -- a jump
  case h_4 offset hw =>
    subst hp
    obtain ⟨m, t, rfl, goal, more⟩ := jumps (j := 0) inside (by omega) (ends 0 (Nat.succ_pos _)) run
    obtain ⟨a', runs, rest⟩ := ih m (by omega) t _ a (Nat.le_of_lt (inside t goal)) like more
    exact ⟨a', .step (by simp only [Armv6M.step, hw, goal, Option.map_some]) runs, rest⟩
  -- a load of a constant
  case h_5 t offset hw =>
    split at hp
    case h_2 =>
      subst hp
      exact absurd (ends 0 (by decide)) run.not_stuck
    case h_1 v hv =>
      subst hp
      split at hv
      case isFalse => cases hv
      rename_i al
      obtain ⟨m, rfl, more⟩ := over (constant_calculates ..)
      have some_line : 0 < (constant (place (low t)) v).length := by
        unfold constant
        split
        · exact Nat.succ_pos _
        · split <;> exact Nat.succ_pos _
      have like := Same.like (r := (constant (place (low t)) v).foldl exec s.regs)
        (fun j _ => by rw [constant_read, exec, read_write]) (Sat.Arm.load_like like t v)
      obtain ⟨a', runs, rest⟩ := ih m (by simp only; omega) (k + 1) _ _ hk' like (after ▸ more)
      exact ⟨a', .step (by simp only [Armv6M.step, hw, al, ↓reduceIte, hv, Option.map_some]) runs, rest⟩
  -- an instruction that does nothing
  case h_6 hw =>
    subst hp
    obtain ⟨m, rfl, more⟩ := over rfl
    have like : Like true (exec s.regs (.imm .add 0#5 0#5 0#32)) a :=
      Same.like (fun j _ => by
        simp only [exec, read_write]
        split
        · rename_i hj; rw [hj, Sat.Arm.read_zero]
        · rfl) like
    obtain ⟨a', runs, rest⟩ := ih m (Nat.lt_succ_self _) (k + 1) _ _ hk' like (after ▸ more)
    exact ⟨a', .step (by simp only [Armv6M.step, hw]; rfl) runs, rest⟩
  -- a calculation
  case h_7 i bx branch jump load nop hw =>
    subst hp
    have plain := translate_plain i
    obtain ⟨m, rfl, more⟩ := over (expands_calculate plain)
    have like := (expands_same plain (r := s.regs) (fun _ _ => rfl)).like (Sat.Arm.translate_like like i fun _ => rfl)
    have some_line := body_ne_nil nop load branch jump bx
    obtain ⟨a', runs, rest⟩ := ih m (by simp only; omega) (k + 1) _ _ hk' like (after ▸ more)
    refine ⟨a', .step ?_ runs, rest⟩
    cases i with
    | bx m => exact absurd rfl (bx m)
    | branch c offset => exact absurd rfl (branch c offset)
    | jump offset => exact absurd rfl (jump offset)
    | ldrPc t offset => exact absurd rfl (load t offset)
    | _ => simp only [Armv6M.step, hw]

/--
What the image is for. If the image runs from a state that matches the state of the Arm code, and returns with an odd
number in `x1`, then the Arm code returns to the same address, and its registers and flags match again.
-/
theorem returns_of_image {code : List (BitVec 16)} {aligned : Bool} {img : Image} {memory : List Region} {e : Exit}
    {s : State} {a : Armv6M.State} (h : image code aligned = some img) (like : Like true s.regs a)
    (run : Returns img.code memory e 0 s) (odd : (read e.regs 1#5).getLsbD 0 = true) :
    ∃ a', Armv6M.Returns code aligned ⟨e.target, a'⟩ 0 a ∧ Ends true e.regs a' ∧ e.mem = s.mem := by
  obtain ⟨n, run⟩ := returnsIn_of_returns run
  exact returns_of_part h odd n 0 s a (Nat.zero_le _) like run

end Matchmark.Prove.ArmImage
