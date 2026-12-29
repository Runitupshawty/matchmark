/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Linear

/-!
# Loads and stores whose address depends on the input

`table[i]` is in one of the cells of the table, and the solver has to find out in which. A row holds how far the
address is behind the first cell. Its bits choose: the highest one between the two halves of the table, the next one
between the two halves of that, and so on. So a load of one of `n` numbers makes `n - 1` choices. If the numbers are
given and each bit changes them by the same exclusive or (`Linear`), it makes four instructions for each bit instead.
A store makes a choice for each number, between the stored one and the old one.

A literal says whether the address is that of a number in the table at all. If it is not, the place goes to
`nowhere`, as at a way out of the code. So there is a proof only if the solver shows that this cannot happen.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- The cells of the number of `n` bytes at this address, if code may load it, or store there. -/
def Layout.element (l : Layout) (base : Nat) (plus : Word) (n : Nat) (store : Bool) : Option (List Slot) :=
  (l.find base plus).bind fun slot =>
    bif Nat.ble n (bif store then slot.store else slot.load) then
      bif slot.cell.word then bif n.beq 4 then some [slot] else none
      else (l.bytes base plus n).bind fun slots =>
        bif !store || slots.all fun slot => Nat.ble 1 slot.store then some slots else none
    else none

/-- The cells of `count` such numbers, one behind the other. -/
def Layout.elements (l : Layout) (base n : Nat) (store : Bool) : (count : Nat) → (plus : Word) →
    Option (List (List Slot))
  | 0, _ => some []
  | count + 1, plus => (l.element base plus n store).bind fun slots =>
    (l.elements base n store count (plus + .ofNat 32 n)).map (slots :: ·)

/-- A row with the number in these cells. -/
def Paths.content (s : Paths) (row : Rows) : List Slot → Nat × Paths
  | [slot] => (row slot.number, s)
  | slots => readyList (slots.map fun slot => row slot.number) s.join

/--
A row with the number that the bits of row `d` choose from `2 ^ depth` ones. `bit` is the lowest of these bits. Behind
the end of the list, it is one of those in the list.
-/
def Paths.select (s : Paths) (row : Rows) (d bit : Nat) : (depth : Nat) → List (List Slot) → Nat × Paths
  | _, [] => (0, s)
  | 0, slots :: _ => s.content row slots
  | depth + 1, all =>
    match all.drop (2 ^ depth) with
    | [] => s.select row d bit depth all
    | high =>
      let (x, s) := s.select row d bit depth high
      let (y, s) := s.select row d bit depth (all.take (2 ^ depth))
      ready x fun x => ready y fun y => s.choose ⟨d, bit + depth, true⟩ x y

/-- The numbers in these cells, if each is in one cell and the same in every run. -/
def Paths.given (s : Paths) (row : Rows) : List (List Slot) → Option (List Nat)
  | [] => some []
  | [slot] :: rest => ((Total.ofRow s.sums (row slot.number)).bind Total.number).bind fun v =>
    (s.given row rest).map (v.toNat :: ·)
  | _ => none

/-- As `Paths.select`, but without choices if each bit changes the numbers by the same exclusive or. -/
def Paths.pick (s : Paths) (row : Rows) (d bit depth : Nat) (all : List (List Slot)) : Nat × Paths :=
  -- for a few numbers the choices are as short
  match bif Nat.ble 4 depth then (s.given row all).bind fun numbers => (basis depth numbers).bind fun (first, more) =>
      s.linear row d bit first more else none with
  | some found => found
  | none => s.select row d bit depth all

/-- For each of these cells a row with its part of the number in row `x`. -/
def Paths.pieces (s : Paths) (x : Nat) : List Slot → List Nat × Paths
  | slot :: slots => bif slot.cell.word then ([x], s) else s.bytes x 0 (slots.length + 1)
  | [] => ([], s)

/-- Puts the number in row `x` into the cells that the bits of row `d` choose in the same way, if `on` is true. -/
def Paths.fill (s : Paths) (x d bit : Nat) : (depth : Nat) → (on : Lit) → List (List Slot) → Rows → Rows × Paths
  | _, _, [], row => (row, s)
  | 0, on, slots :: _, row =>
    let (zs, s) := s.pieces x slots
    let (ws, s) := s.chooseAll on (putAll slots zs row) row (slots.map (·.number))
    (putAll slots ws row, s)
  | depth + 1, on, all, row =>
    match all.drop (2 ^ depth) with
    | [] => s.fill x d bit depth on all row
    | high =>
      let (up, s) := s.both on ⟨d, bit + depth, true⟩
      let (down, s) := s.both on ⟨d, bit + depth, false⟩
      let (row, s) := s.fill x d bit depth down (all.take (2 ^ depth)) row
      s.fill x d bit depth up high row

/-- A register that is not `rs1`, for the instructions that work out an address. Nothing else of it is kept. -/
def scratch (rs1 : Reg) : Reg := if rs1 = 31#5 then 30#5 else 31#5

/-- Works out how far the address `rs1 + offset` is behind the start of the table, in the `scratch` register. -/
def Paths.behind (s : Paths) (row : Rows) (t : Table) (rs1 : Reg) (offset : Word) : Option State :=
  let o := scratch rs1
  (Sat.step (s.state (setRow row o t.reg.toNat)) (.reg .sub o rs1 o)).bind fun u =>
  Sat.step u (.imm .add o o (offset - t.first))

/-- Two rows: how far the address `rs1 + offset` is behind the start of the table, and whether that is below `size`. -/
def Paths.distance (s : Paths) (row : Rows) (t : Table) (rs1 : Reg) (offset : Word) (size : Nat) :
    Option (Nat × Nat × Paths) :=
  let o := scratch rs1
  (s.behind row t rs1 offset).bind fun u =>
  (Sat.step u (.imm .sltu o o (.ofNat 32 size))).map fun v => (u.row o.toNat, v.row o.toNat, s.having v)

/--
Whether the mix of the number in row `d` shows that it is below `count * n`, and a multiple of `n`. For that, it has to
be zero in all bits but those of the largest power of two in `count * n`, and in those below `n`.
-/
def State.inside (s : State) (d count n : Nat) : Bool :=
  match s.mixOf d (Total.ofRow s.sums d) with
  | some t => ready t fun t => t.beq (Mix.masked t (2 ^ (count * n).log2 - n))
  | none => false

/-- A literal that is true if `on` is and the lowest bits of row `d` are zero, as many as this. -/
def Paths.zeros (s : Paths) (d : Nat) (on : Lit) : Nat → Lit × Paths
  | 0 => (on, s)
  | bits + 1 =>
    let (l, s) := s.zeros d on bits
    s.both l ⟨d, bits, false⟩

/-- The depth of the tree over so many numbers. -/
def depthOf (count : Nat) : Nat := count.log2 + 1

/--
What a load or store of `n` bytes needs: the cells of the table, the row that says how far the address is behind its
start, and a literal that is true if a number of the table is there. There is no literal if that is so in every run.
-/
def Paths.within (s : Paths) (layout : Layout) (row : Rows) (t : Table) (rs1 : Reg) (offset : Word) (n : Nat)
    (store : Bool) : Option (List (List Slot) × Nat × Option Lit × Paths) :=
  bif Nat.ble (n.log2 + depthOf t.count) 32 && Nat.ble 1 t.count then
    (layout.elements t.reg.toNat n store t.count t.first).bind fun all =>
    (s.behind row t rs1 offset).bind fun u =>
      ready (u.row (scratch rs1).toNat) fun d =>
        bif u.inside d t.count n then some (all, d, none, s.having u)
        else (s.distance row t rs1 offset (t.count * n)).map fun (d, less, s) =>
          ready d fun d => ready less fun less =>
            let (hit, s) := s.zeros d ⟨less, 0, true⟩ n.log2
            (all, d, some hit, s)
  else none

/--
The rows behind a load or store in its table, and a literal that is true if a number of the table is there. There is no
literal if that is so in every run.
-/
def Paths.lookup (s : Paths) (layout : Layout) (p : Place) (i : Instr) : Option (Option Lit × Rows × Paths) :=
  (layout.tables.find? fun t => t.index.beq p.index).bind fun t =>
    match i with
    | .load op rd rs1 offset =>
      (s.within layout p.row t rs1 offset op.size false).bind fun (all, d, hit, s) =>
        let (z, s) := s.pick p.row d op.size.log2 (depthOf t.count) all
        ready z fun z => (s.loaded p.row op rd z).map fun (row, s) => (hit, row, s)
    | .store op rs1 rs2 offset =>
      (s.within layout p.row t rs1 offset op.size true).map fun (all, d, hit, s) =>
        -- it does not matter what is stored if `hit` is false, so the first literal is one that is always true
        let (row, s) := s.fill (p.row rs2.toNat) d op.size.log2 (depthOf t.count) ⟨p.row 0, 0, false⟩ all p.row
        (hit, row, s)
    | _ => none

/-! ## What is true for one input -/

variable {s : Paths} {p : Place} {vs : List Word} {course : Course} {here : Bool} {now : RV32.State}
  {parts : List Region} {cells : List (Word × Nat)} {start : RV32.State} {layout : Layout} {r : Regs}

/-- The number of `n` bytes at address `a` is in these cells, and code may load it, or store there. -/
structure Element (slots : List Slot) (parts : List Region) (r : Regs) (cells : List (Word × Nat)) (a : Word) (n : Nat)
    (store : Bool) : Prop where
  allowed : allowed parts a n store = true
  store : store = true → ∀ slot ∈ slots, 0 < slot.store
  kind : (∃ slot, slots = [slot] ∧ slot.cell.word = true ∧ slot.Holds parts r cells ∧ slot.cell.address r = a ∧ n = 4) ∨
    ∃ slot rest, slots = slot :: rest ∧ slot.cell.word = false ∧ Found slots parts r cells a n

/-- The cells of a layout are where the start and a constant say. -/
theorem Layout.Holds.element {t : Table} {plus : Word} {n : Nat} {store : Bool} {slots : List Slot}
    (h : layout.Holds parts r cells) (hn : n ∈ [1, 2, 4])
    (found : layout.element t.reg.toNat plus n store = some slots) :
    Element slots parts r cells (read r t.reg + plus) n store := by
  unfold Layout.element at found
  obtain ⟨slot, hslot, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨hs, base, offset⟩ := h.find hslot
  have address : slot.cell.address r = read r t.reg + plus := by
    rw [Cell.address, BitVec.eq_of_toNat_eq base, offset]
  cases ok : Nat.ble n (bif store then slot.store else slot.load) with
  | false => rw [ok] at found; cases found
  | true =>
    rw [ok, Bool.cond_true] at found
    have enough := Nat.le_of_ble_eq_true ok
    have allowed : RV32.allowed parts (read r t.reg + plus) n store = true := by
      rw [← address]
      cases store with
      | true => exact hs.store n hn enough
      | false => exact hs.load n hn enough
    have pos : 0 < n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> decide
    cases word : slot.cell.word with
    | true =>
      rw [word, Bool.cond_true] at found
      cases four : n.beq 4 with
      | false => rw [four] at found; cases found
      | true =>
        rw [four, Bool.cond_true] at found
        cases found
        refine ⟨allowed, fun w slot' h => ?_, .inl ⟨slot, rfl, word, hs, address, Nat.eq_of_beq_eq_true four⟩⟩
        cases List.mem_singleton.1 h
        subst w
        exact Nat.lt_of_lt_of_le pos enough
    | false =>
      rw [word, Bool.cond_false] at found
      obtain ⟨slots', hb, found⟩ := Option.bind_eq_some_iff.1 found
      cases each : !store || slots'.all fun slot => Nat.ble 1 slot.store with
      | false => rw [each] at found; cases found
      | true =>
        rw [each, Bool.cond_true] at found
        cases found
        obtain ⟨length, holds⟩ := h.bytes hb
        have cells : Found slots parts r cells (read r t.reg + plus) n := by
          refine ⟨length, fun k slot hk => ?_⟩
          obtain ⟨hs, size, base, offset⟩ := holds k slot hk
          exact ⟨hs, size, by rw [Cell.address, BitVec.eq_of_toNat_eq base, offset, BitVec.add_assoc]⟩
        refine ⟨allowed, fun w slot' h => ?_, .inr ?_⟩
        · subst w
          exact Nat.le_of_ble_eq_true (List.all_eq_true.1 each slot' h)
        · cases slots with
          | nil => exact absurd pos (Nat.not_lt.2 (Nat.le_of_eq length.symm))
          | cons first rest =>
            refine ⟨first, rest, rfl, ?_, cells⟩
            have size := (holds 0 first rfl).2.1
            cases w : first.cell.word with
            | false => rfl
            | true => rw [Cell.size, w] at size; cases size

/-- Number `j` of these is `j * n` bytes behind the first. -/
def Elements (all : List (List Slot)) (parts : List Region) (r : Regs) (cells : List (Word × Nat)) (a : Nat → Word)
    (n : Nat) (store : Bool) : Prop :=
  ∀ j slots, all[j]? = some slots → Element slots parts r cells (a j) n store

theorem Layout.Holds.elements {t : Table} {plus : Word} {n count : Nat} {store : Bool} {all : List (List Slot)}
    (h : layout.Holds parts r cells) (hn : n ∈ [1, 2, 4])
    (found : layout.elements t.reg.toNat n store count plus = some all) :
    all.length = count ∧
      Elements all parts r cells (fun j => read r t.reg + plus + .ofNat 32 (j * n)) n store := by
  induction count generalizing plus all with
  | zero => cases found; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | succ count ih =>
    obtain ⟨slots, hs, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.1 found
    obtain ⟨length, others⟩ := ih hr
    refine ⟨congrArg (· + 1) length, fun j slots' hj => ?_⟩
    cases j with
    | zero =>
      cases hj
      simpa using h.element hn hs
    | succ j =>
      have next : read r t.reg + plus + .ofNat 32 ((j + 1) * n) =
          read r t.reg + (plus + .ofNat 32 n) + .ofNat 32 (j * n) := by
        rw [Nat.succ_mul, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      show Element slots' parts r cells (read r t.reg + plus + .ofNat 32 ((j + 1) * n)) n store
      rw [next]
      exact others j slots' hj

theorem Elements.take {all : List (List Slot)} {a : Nat → Word} {n k : Nat} {store : Bool}
    (h : Elements all parts r cells a n store) : Elements (all.take k) parts r cells a n store := by
  intro j slots hj
  rw [List.getElem?_take] at hj
  split at hj
  · exact h j slots hj
  · cases hj

theorem Elements.drop {all : List (List Slot)} {a : Nat → Word} {n k : Nat} {store : Bool}
    (h : Elements all parts r cells a n store) :
    Elements (all.drop k) parts r cells (fun j => a (k + j)) n store := by
  intro j slots hj
  rw [List.getElem?_drop] at hj
  exact h _ slots hj

/-! ### Loads -/

theorem Paths.content_holds {row : Rows} {mem : Mem} {slots : List Slot} {a : Word} {n : Nat} {store : Bool}
    (sound : s.Sound vs course) (hn : n ≤ 4)
    (cell : ∀ i b m, course.cells[i]? = some (b, m) → Puts vs (row (32 + i)) (readMem mem b m))
    (element : Element slots parts r course.cells a n store) :
    ∃ vs', vs <+: vs' ∧ (s.content row slots).2.Sound vs' course ∧ (s.content row slots).2.places = s.places ∧
      Puts vs' (s.content row slots).1 (readMem mem a n) := by
  rcases element.kind with ⟨slot, rfl, word, hs, rfl, rfl⟩ | ⟨slot, rest, rfl, word, found⟩
  · refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    have := cell _ _ _ hs.address
    rwa [Nat.add_sub_cancel' hs.number, Cell.size, word] at this
  · have := join_holds sound (by rwa [List.length_map, found.length])
      (Found.rows (start := ⟨r, mem⟩) cell found)
    rw [List.length_map, found.length] at this
    cases rest with
    | nil => exact this
    | cons second rest =>
      have same : s.content row (slot :: second :: rest) =
        s.join ((slot :: second :: rest).map fun slot => row slot.number) := readyList_eq ..
      rwa [same]

/-- The number that some bits of `v` name. -/
def chosen (v : Word) (bit depth : Nat) : Nat := v.toNat / 2 ^ bit % 2 ^ depth

theorem chosen_succ (v : Word) (bit depth : Nat) :
    chosen v bit (depth + 1) = (bif v.getLsbD (bit + depth) then 2 ^ depth else 0) + chosen v bit depth := by
  unfold chosen
  rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, Nat.testBit_div_two_pow, Nat.add_comm bit depth, BitVec.getLsbD,
    Nat.add_comm]
  cases v.toNat.testBit (depth + bit) <;> simp

theorem settles_bit {d bit : Nat} {v : Word} (hd : Puts vs d v) (hb : bit < 32) (value : Bool) :
    Settles vs ⟨d, bit, value⟩ (v.getLsbD bit == value) :=
  ⟨hb, fun rows hr => by rw [Lit.eval, hd rows hr]⟩

theorem Paths.select_holds {row : Rows} {mem : Mem} {d bit depth n : Nat} {all : List (List Slot)} {a : Nat → Word}
    {v : Word} {store : Bool} (sound : s.Sound vs course) (hn : n ≤ 4) (hb : bit + depth ≤ 32)
    (cell : ∀ i b m, course.cells[i]? = some (b, m) → Puts vs (row (32 + i)) (readMem mem b m))
    (hd : Puts vs d v) (some : all ≠ []) (elements : Elements all parts r course.cells a n store) :
    ∃ vs' w, vs <+: vs' ∧ (s.select row d bit depth all).2.Sound vs' course ∧
      (s.select row d bit depth all).2.places = s.places ∧ Puts vs' (s.select row d bit depth all).1 w ∧
      (chosen v bit depth < all.length → w = readMem mem (a (chosen v bit depth)) n) := by
  induction depth generalizing s vs all a with
  | zero =>
    cases all with
    | nil => exact absurd rfl some
    | cons slots rest =>
      obtain ⟨vs', le, sound', same, hz⟩ := content_holds sound hn cell (elements 0 slots rfl)
      exact ⟨vs', _, le, sound', same, hz, fun _ => by rw [chosen, Nat.pow_zero, Nat.mod_one]⟩
  | succ depth ih =>
    have hb' : bit + depth < 32 := hb
    cases all with
    | nil => exact absurd rfl some
    | cons slots rest =>
      unfold Paths.select
      split
      · rename_i none
        obtain ⟨vs', w, le, sound', same, hz, hw⟩ := ih sound (Nat.le_of_lt hb') cell hd some elements
        refine ⟨vs', w, le, sound', same, hz, fun less => ?_⟩
        have short := List.drop_eq_nil_iff.1 none
        rw [chosen_succ] at less ⊢
        cases high : v.getLsbD (bit + depth) with
        | true =>
          rw [high, Bool.cond_true] at less
          exact absurd (Nat.lt_of_lt_of_le less short) (Nat.not_lt.2 (Nat.le_add_right ..))
        | false =>
          rw [high, Bool.cond_false, Nat.zero_add] at less
          rw [Bool.cond_false, Nat.zero_add]
          exact hw less
      · rename_i high more
        obtain ⟨vs1, x, le1, sound1, same1, hx, wx⟩ :=
          ih sound (Nat.le_of_lt hb') cell hd more (elements.drop (k := 2 ^ depth))
        obtain ⟨vs2, y, le2, sound2, same2, hy, wy⟩ :=
          ih sound1 (Nat.le_of_lt hb') (fun i b m hi => (cell i b m hi).mono le1) (hd.mono le1)
            (all := (slots :: rest).take (2 ^ depth))
            (fun e => (List.take_eq_nil_iff.1 e).elim (fun e => absurd e (Nat.ne_of_gt (Nat.two_pow_pos _)))
              fun e => nomatch e)
            elements.take
        simp only [Sat.ready_eq]
        obtain ⟨vs3, le3, sound3, same3, hz⟩ :=
          choose_holds sound2 (settles_bit (hd.mono (le1.trans le2)) hb' true) (hx.mono le2) hy
        refine ⟨vs3, _, (le1.trans le2).trans le3, sound3, same3.trans (same2.trans same1), hz, fun less => ?_⟩
        rw [chosen_succ] at less ⊢
        cases high : v.getLsbD (bit + depth) with
        | true =>
          rw [high, Bool.cond_true] at less
          exact wx (by rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm .. ▸ less))
        | false =>
          rw [high, Bool.cond_false, Nat.zero_add] at less
          rw [Bool.cond_false, Nat.zero_add]
          refine wy ?_
          rw [List.length_take]
          exact Nat.lt_min.2 ⟨Nat.mod_lt _ (Nat.two_pow_pos _), less⟩

theorem placeAt_chosen (v : Word) (bit depth : Nat) :
    placeAt (fun k => v.getLsbD (bit + k)) depth = chosen v bit depth := by
  induction depth with
  | zero => rw [chosen, Nat.pow_zero, Nat.mod_one, placeAt]
  | succ depth ih => rw [chosen_succ, placeAt, ih]

theorem Paths.given_holds {row : Rows} {mem : Mem} {n : Nat} {all : List (List Slot)} {numbers : List Nat}
    {a : Nat → Word} {store : Bool} (sound : s.Sound vs course) (hn : n ≤ 4)
    (cell : ∀ i b m, course.cells[i]? = some (b, m) → Puts vs (row (32 + i)) (readMem mem b m))
    (elements : Elements all parts r course.cells a n store) (h : s.given row all = some numbers) {j : Nat}
    (hj : j < all.length) : numbers[j]? = some (readMem mem (a j) n).toNat := by
  induction all generalizing numbers j a with
  | nil => cases hj
  | cons slots rest ih =>
    unfold Paths.given at h
    split at h
    · rename_i none
      cases none
    · rename_i slot rest' split
      cases split
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨numbers', hs, rfl⟩ := Option.map_eq_some_iff.1 h
      cases j with
      | zero =>
        obtain ⟨vs', le, sound', -, hz⟩ := content_holds sound hn cell (elements 0 _ rfl)
        obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.1 hv
        have hr := starts_getD vs'
        have same : readMem mem (a 0) n = v := (hz _ hr).symm.trans
          ((Total.ofRow_holds (sound.sums _ (hr.of_prefix le)) ht).trans (Total.number_holds hv))
        rw [same]
        rfl
      | succ j =>
        exact ih (a := fun j => a (j + 1)) (fun j slots hj => elements (j + 1) slots hj) hs (Nat.lt_of_succ_lt_succ hj)
    · cases h

theorem Paths.pick_holds {row : Rows} {mem : Mem} {d bit depth n : Nat} {all : List (List Slot)} {a : Nat → Word}
    {v : Word} {store : Bool} {now : Regs} (sound : s.Sound vs course) (hn : n ≤ 4) (hb : bit + depth ≤ 32)
    (regs : ∀ i : Reg, Puts vs (row i.toNat) (read now i))
    (cell : ∀ i b m, course.cells[i]? = some (b, m) → Puts vs (row (32 + i)) (readMem mem b m))
    (hd : Puts vs d v) (some : all ≠ []) (elements : Elements all parts r course.cells a n store) :
    ∃ vs' w, vs <+: vs' ∧ (s.pick row d bit depth all).2.Sound vs' course ∧
      (s.pick row d bit depth all).2.places = s.places ∧ Puts vs' (s.pick row d bit depth all).1 w ∧
      (chosen v bit depth < all.length → w = readMem mem (a (chosen v bit depth)) n) := by
  unfold Paths.pick
  split
  · rename_i found h
    cases large : Nat.ble 4 depth <;> rw [large] at h
    · cases h
    · obtain ⟨numbers, hg, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨first, more⟩, hb', h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨vs', le, sound', same, hz⟩ := linear_holds sound regs hd hb (basis_inside hb') h
      refine ⟨vs', _, le, sound', same, hz, fun less => ?_⟩
      have entry := given_holds sound hn cell elements hg less
      rw [← placeAt_chosen] at entry
      rw [← basis_holds hb' _ entry, placeAt_chosen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact select_holds sound hn hb cell hd some elements

/-! ### Stores -/

theorem Element.covers {slots : List Slot} {a : Word} {n : Nat} (h : Element slots parts r cells a n true) :
    Covers slots parts r cells a n := by
  have store := h.store rfl
  rcases h.kind with ⟨slot, rfl, word, hs, rfl, rfl⟩ | ⟨_, _, _, _, found⟩
  · have := hs.covers (store slot (.head _))
    rwa [Cell.size, word] at this
  · exact found.covers store

theorem Paths.pieces_holds {x n : Nat} {v a : Word} {mem : Mem} {slots : List Slot} {store : Bool}
    (sound : s.Sound vs course) (hn : n ≤ 4) (hx : Puts vs x v) (element : Element slots parts r cells a n store) :
    ∃ vs', vs <+: vs' ∧ (s.pieces x slots).2.Sound vs' course ∧ (s.pieces x slots).2.places = s.places ∧
      slots.length = (s.pieces x slots).1.length ∧
      ∀ (k : Nat) (slot : Slot) (z : Nat), slots[k]? = some slot → (s.pieces x slots).1[k]? = some z →
        Puts vs' z (readMem (writeMem mem a v n) (slot.cell.address r) slot.cell.size) := by
  rcases element.kind with ⟨slot, rfl, word, hs, rfl, rfl⟩ | ⟨slot, rest, rfl, word, found⟩
  · simp only [Paths.pieces, word, Bool.cond_true]
    refine ⟨vs, List.prefix_rfl, sound, by trivial, by trivial, fun
      | 0, _, _, rfl, rfl => ?_⟩
    rw [Cell.size, word, Bool.cond_true, read_write_four]
    exact hx
  · simp only [Paths.pieces, word, Bool.cond_false]
    have length : rest.length + 1 = n := found.length
    obtain ⟨vs', le, sound', same, long, bytes⟩ :=
      bytes_holds (k := 0) (n := rest.length + 1) sound (by rwa [Nat.zero_add, length]) hx
    exact ⟨vs', le, sound', same, long.symm, found.new hn fun j z hz => Nat.zero_add j ▸ bytes j z hz⟩

/-- What a store does if `on` is true. -/
def storeIf (on : Bool) (now : RV32.State) (a v : Word) (n : Nat) : RV32.State :=
  bif on then ⟨now.regs, writeMem now.mem a v n⟩ else now

theorem Paths.leaf_holds {row : Rows} {on : Lit} {value : Bool} {zs : List Nat} {slots : List Slot} {a v : Word}
    {n : Nat} (sound : s.Sound vs course) (hon : Settles vs on value)
    (rows : ∀ i < 32 + course.cells.length, Puts vs (row i) (held course.cells now i))
    (covers : Covers slots parts r course.cells a n) (long : slots.length = zs.length)
    (new : ∀ (k : Nat) (slot : Slot) (z : Nat), slots[k]? = some slot → zs[k]? = some z →
      Puts vs z (readMem (writeMem now.mem a v n) (slot.cell.address r) slot.cell.size)) :
    ∃ vs', vs <+: vs' ∧
      (s.chooseAll on (putAll slots zs row) row (slots.map (·.number))).2.Sound vs' course ∧
      (s.chooseAll on (putAll slots zs row) row (slots.map (·.number))).2.places = s.places ∧
      ∀ i < 32 + course.cells.length,
        Puts vs' (putAll slots (s.chooseAll on (putAll slots zs row) row (slots.map (·.number))).1 row i)
          (held course.cells (storeIf value now a v n) i) := by
  have regs (i : Reg) : Puts vs (row i.toNat) (read now.regs i) :=
    held_reg course.cells now i ▸ rows i.toNat (Nat.lt_add_right _ i.isLt)
  have written : ∀ i < 32 + course.cells.length,
      Puts vs (putAll slots zs row i) (held course.cells ⟨now.regs, writeMem now.mem a v n⟩ i) :=
    holds_rows (fun i => (putAll_reg covers long i).symm ▸ regs i)
      (putAll_holds (fun i b m hi => held_cell now hi ▸
        rows (32 + i) (Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 hi).1 32)) covers long new).1
  have inside : ∀ i ∈ slots.map (·.number), i < 32 + course.cells.length := by
    intro i hi
    obtain ⟨slot, hs, rfl⟩ := List.mem_map.1 hi
    have hs := (covers.holds slot hs).1
    exact Nat.add_sub_cancel' hs.number ▸ Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 hs.address).1 32
  obtain ⟨vs', le, sound', same, hz⟩ := chooseAll_holds sound hon (fun i hi => written i (inside i hi))
    fun i hi => rows i (inside i hi)
  refine ⟨vs', le, sound', same, fun i hi => ?_⟩
  have count : slots.length = (s.chooseAll on (putAll slots zs row) row (slots.map (·.number))).1.length := by
    rw [chooseAll_length, List.length_map]
  rcases putAll_apply (row := row) (j := i) count with ⟨k, slot, z, hslot, hk, rfl, same⟩ | ⟨others, same⟩
  · have := hz k slot.number (by rw [List.getElem?_map, hslot]; rfl)
    rw [List.getD, hk] at this
    rw [same]
    cases value <;> exact this
  · rw [same]
    have old := rows i hi
    have new := written i hi
    rcases putAll_apply (row := row) (j := i) long with ⟨k, slot, _, hslot, _, number, _⟩ | ⟨_, same⟩
    · exact absurd number.symm (others slot (List.mem_of_getElem? hslot))
    · rw [same] at new
      cases value
      · exact old.mono le
      · exact new.mono le

theorem Paths.fill_holds {row : Rows} {x d bit depth n : Nat} {on : Lit} {value : Bool} {all : List (List Slot)}
    {a : Nat → Word} {v w : Word} (sound : s.Sound vs course) (hn : n ≤ 4) (hb : bit + depth ≤ 32)
    (rows : ∀ i < 32 + course.cells.length, Puts vs (row i) (held course.cells now i))
    (hd : Puts vs d v) (hx : Puts vs x w) (hon : Settles vs on value) (some : all ≠ [])
    (elements : Elements all parts r course.cells a n true) :
    ∃ vs' now', vs <+: vs' ∧ (s.fill x d bit depth on all row).2.Sound vs' course ∧
      (s.fill x d bit depth on all row).2.places = s.places ∧
      (∀ i < 32 + course.cells.length,
        Puts vs' ((s.fill x d bit depth on all row).1 i) (held course.cells now' i)) ∧
      (value = false → now' = now) ∧
      (chosen v bit depth < all.length → now' = storeIf value now (a (chosen v bit depth)) w n) := by
  induction depth generalizing s vs all a row on value now with
  | zero =>
    cases all with
    | nil => exact absurd rfl some
    | cons slots rest =>
      have element := elements 0 slots rfl
      obtain ⟨vs1, le1, sound1, same1, long, new⟩ := pieces_holds (mem := now.mem) sound hn hx element
      obtain ⟨vs2, le2, sound2, same2, rows⟩ := leaf_holds sound1 (hon.mono le1)
        (fun i hi => (rows i hi).mono le1) element.covers long new
      have first : chosen v bit 0 = 0 := Nat.mod_one _
      exact ⟨vs2, _, le1.trans le2, sound2, same2.trans same1, rows, fun h => h ▸ rfl, fun _ => by rw [first]⟩
  | succ depth ih =>
    have hb' : bit + depth < 32 := hb
    cases all with
    | nil => exact absurd rfl some
    | cons slots rest =>
      unfold Paths.fill
      split
      · rename_i none
        obtain ⟨vs', now', le, sound', same, rows, off, hw⟩ :=
          ih sound (Nat.le_of_lt hb') rows hd hx hon some elements
        refine ⟨vs', now', le, sound', same, rows, off, fun less => ?_⟩
        have short := List.drop_eq_nil_iff.1 none
        rw [chosen_succ] at less ⊢
        cases high : v.getLsbD (bit + depth) with
        | true =>
          rw [high, Bool.cond_true] at less
          exact absurd (Nat.lt_of_lt_of_le less short) (Nat.not_lt.2 (Nat.le_add_right ..))
        | false =>
          rw [high, Bool.cond_false, Nat.zero_add] at less
          rw [Bool.cond_false, Nat.zero_add]
          exact hw less
      · rename_i high more
        obtain ⟨vs1, le1, sound1, same1, up⟩ := both_holds sound hon (settles_bit hd hb' true)
        have le := le1
        obtain ⟨vs2, le2, sound2, same2, down⟩ :=
          both_holds sound1 (hon.mono le) (settles_bit (hd.mono le) hb' false)
        have le := le.trans le2
        obtain ⟨vs3, now1, le3, sound3, same3, rows, off, low⟩ :=
          ih sound2 (Nat.le_of_lt hb') (fun i hi => (rows i hi).mono le) (hd.mono le) (hx.mono le) down
            (all := (slots :: rest).take (2 ^ depth))
            (fun e => (List.take_eq_nil_iff.1 e).elim (fun e => absurd e (Nat.ne_of_gt (Nat.two_pow_pos _)))
              fun e => nomatch e)
            elements.take
        have le := le.trans le3
        obtain ⟨vs4, now2, le4, sound4, same4, rows, off', up⟩ :=
          ih sound3 (Nat.le_of_lt hb') rows (hd.mono le) (hx.mono le) (up.mono (le2.trans le3)) more
            (elements.drop (k := 2 ^ depth))
        refine ⟨vs4, now2, le.trans le4, sound4, same4.trans (same3.trans (same2.trans same1)), rows,
          fun h => ?_, fun less => ?_⟩
        · subst h
          rw [off' (Bool.false_and _), off (Bool.false_and _)]
        rw [chosen_succ] at less ⊢
        cases high : v.getLsbD (bit + depth) with
        | true =>
          rw [high] at less off up
          rw [up (by rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm .. ▸ less)),
            off (Bool.and_false _), Bool.cond_true]
          exact congrArg (storeIf · _ _ _ _) (Bool.and_true _)
        | false =>
          rw [high, Bool.cond_false, Nat.zero_add] at less
          rw [high] at off' low
          rw [off' (Bool.and_false _), Bool.cond_false, Nat.zero_add,
            low (by rw [List.length_take]; exact Nat.lt_min.2 ⟨Nat.mod_lt _ (Nat.two_pow_pos _), less⟩)]
          exact congrArg (storeIf · _ _ _ _) (Bool.and_true _)

/-! ### Where the address is -/

theorem Paths.zeros_holds {d bits : Nat} {on : Lit} {value : Bool} {v : Word} (sound : s.Sound vs course)
    (hon : Settles vs on value) (hd : Puts vs d v) (few : bits ≤ 32) :
    ∃ vs', vs <+: vs' ∧ (s.zeros d on bits).2.Sound vs' course ∧ (s.zeros d on bits).2.places = s.places ∧
      Settles vs' (s.zeros d on bits).1 (value && decide (v.toNat % 2 ^ bits = 0)) := by
  induction bits with
  | zero =>
    refine ⟨vs, List.prefix_rfl, sound, rfl, ?_⟩
    rw [Nat.pow_zero, Nat.mod_one, decide_eq_true rfl, Bool.and_true]
    exact hon
  | succ bits ih =>
    obtain ⟨vs1, le1, sound1, same1, h1⟩ := ih (Nat.le_of_succ_le few)
    obtain ⟨vs2, le2, sound2, same2, h2⟩ := both_holds sound1 h1 (settles_bit (hd.mono le1) few false)
    refine ⟨vs2, le1.trans le2, sound2, same2.trans same1, ?_⟩
    have split : decide (v.toNat % 2 ^ (bits + 1) = 0) =
        (decide (v.toNat % 2 ^ bits = 0) && (v.getLsbD bits == false)) := by
      rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, BitVec.getLsbD]
      cases v.toNat.testBit bits
      · simp
      · simp
    rw [split, ← Bool.and_assoc]
    exact h2

theorem scratch_ne (rs1 : Reg) : scratch rs1 ≠ 0#5 ∧ rs1 ≠ scratch rs1 := by
  unfold scratch
  split
  · rename_i same
    subst same
    decide
  · rename_i other
    exact ⟨by decide, other⟩

theorem Paths.behind_holds {row : Rows} {t : Table} {rs1 : Reg} {offset : Word} {u : State}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (first : Puts vs t.reg.toNat (read start.regs t.reg)) (h : s.behind row t rs1 offset = some u) :
    ∃ vs' r', vs <+: vs' ∧ (s.having u).Sound vs' course ∧ (∀ rows, Starts vs' rows → u.Fits rows r') ∧
      read r' (scratch rs1) = read r rs1 + offset - (read start.regs t.reg + t.first) := by
  unfold Paths.behind at h
  have ⟨some', other⟩ := scratch_ne rs1
  generalize scratch rs1 = o at *
  obtain ⟨u1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sound1, fits1⟩ := having_holds sound (r := write r o (read start.regs t.reg))
    (fun i rows hr => setRow_fits (fun i => regs i rows hr) (first rows hr) i) h1
  obtain ⟨sound2, fits2⟩ := having_holds (s := s.having u1) sound1 (row := u1.row)
    (fun i rows hr => (fits1 rows hr).row i) h2
  refine ⟨_, _, (List.prefix_append ..).trans (List.prefix_append ..), sound2, fits2, ?_⟩
  have here (r : Regs) (v : Word) : read (write r o v) o = v := by
    simp only [RV32.read, RV32.write, some', ite_false, ite_true]
  have there (r : Regs) (v : Word) : read (write r o v) rs1 = read r rs1 := by
    simp only [RV32.read, RV32.write, other, ite_false]
  simp only [exec, here, there, Op.eval]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  ac_rfl

/-- If all bits of a number are among those of `2 ^ k - n`, it is below `2 ^ k`, and a multiple of `n`. -/
theorem inside_holds {s : State} {rows : Nat → Word} {r : Regs} (fits : s.Fits rows r) {d count n : Nat}
    (hn : n ∈ [1, 2, 4]) (pos : 1 ≤ count) (few : n.log2 + depthOf count ≤ 32) (h : s.inside d count n = true) :
    (rows d).toNat < count * n ∧ (rows d).toNat % 2 ^ n.log2 = 0 := by
  unfold State.inside at h
  split at h
  · rename_i t ht
    rw [Sat.ready_eq] at h
    have mix := fits.mixOf (fun u hu => Total.ofRow_holds fits.sums hu) ht
    have same := Nat.eq_of_beq_eq_true h
    have power : 2 ^ n.log2 = n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> decide
    have npos : 0 < n := power ▸ Nat.two_pow_pos _
    have some' : count * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos pos npos)
    have most : 2 ^ (count * n).log2 ≤ count * n := Nat.log2_self_le some'
    have least : n.log2 ≤ (count * n).log2 :=
      (Nat.le_log2 some').2 (power.symm ▸ Nat.le_mul_of_pos_left n pos)
    have fit : 2 ^ (count * n).log2 - n < 2 ^ 32 := by
      have : count * n < 2 ^ depthOf count * 2 ^ n.log2 := by
        rw [power]
        exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self npos
      rw [← Nat.pow_add, Nat.add_comm] at this
      have := Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) few)
      omega
    have both := mix.masked (.ofNat 32 (2 ^ (count * n).log2 - n))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, ← same] at both
    have value : (rows d).toNat = (rows d).toNat &&& (2 ^ (count * n).log2 - n) := by
      have := congrArg BitVec.toNat (mix.unique both)
      rwa [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at this
    rw [value]
    constructor
    · have : (rows d).toNat &&& (2 ^ (count * n).log2 - n) ≤ 2 ^ (count * n).log2 - n := Nat.and_le_right
      have := Nat.two_pow_pos (count * n).log2
      omega
    · have zero : (2 ^ (count * n).log2 - n) % 2 ^ n.log2 = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.pow_dvd_pow 2 least) (power.symm ▸ Nat.dvd_refl n))
      rw [Nat.and_mod_two_pow, zero, Nat.and_zero]
  · cases h

theorem Paths.distance_holds {row : Rows} {t : Table} {rs1 : Reg} {offset : Word} {size d less : Nat} {s' : Paths}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (first : Puts vs t.reg.toNat (read start.regs t.reg))
    (h : s.distance row t rs1 offset size = some (d, less, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      Puts vs' d (read r rs1 + offset - (read start.regs t.reg + t.first)) ∧
      Settles vs' ⟨less, 0, true⟩
        ((read r rs1 + offset - (read start.regs t.reg + t.first)).ult (.ofNat 32 size)) := by
  unfold Paths.distance at h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  obtain ⟨vs1, r1, le1, sound1, fits1, two⟩ := behind_holds sound regs first hu
  obtain ⟨sound2, fits2⟩ := having_holds (s := s.having u) sound1 (row := u.row)
    (fun i rows hr => (fits1 rows hr).row i) hv
  have ⟨some', _⟩ := scratch_ne rs1
  generalize scratch rs1 = o at *
  have three : read (exec r1 (.imm .sltu o o (.ofNat 32 size))) o =
      bif (read r rs1 + offset - (read start.regs t.reg + t.first)).ult (.ofNat 32 size) then 1#32 else 0#32 := by
    have here (v : Word) : read (write r1 o v) o = v := by
      simp only [RV32.read, RV32.write, some', ite_false, ite_true]
    show read (write _ o (Op.eval .sltu (read r1 o) _)) o = _
    rw [here, two, Op.eval]
    cases (read r rs1 + offset - (read start.regs t.reg + t.first)).ult (.ofNat 32 size) <;> rfl
  have bit (b : Bool) : ((bif b then 1#32 else 0#32).getLsbD 0 == true) = b := by cases b <;> decide
  have hd : Puts vs1 (u.row o.toNat) _ := fun rows hr => ((fits1 rows hr).row o).trans two
  refine ⟨_, le1.trans (List.prefix_append ..), sound2, rfl, hd.mono (List.prefix_append ..), Nat.zero_lt_succ _,
    fun rows hr => ?_⟩
  rw [Lit.eval, (fits2 rows hr).row o, three]
  exact bit _

/-- What the literal of a load or store says. Without one, a number of the table is there. -/
def Hits (vs : List Word) (hit : Option Lit) (value : Bool) : Prop :=
  match hit with
  | some l => Settles vs l value
  | none => value = true

theorem Hits.mono {vs vs' : List Word} {hit : Option Lit} {value : Bool} (h : Hits vs hit value) (le : vs <+: vs') :
    Hits vs' hit value := by
  cases hit with
  | some => exact Settles.mono h le
  | none => exact h

theorem Paths.within_holds {row : Rows} {t : Table} {rs1 : Reg} {offset : Word} {n d : Nat} {store : Bool}
    {all : List (List Slot)} {hit : Option Lit} {s' : Paths} (sound : s.Sound vs course) (hn : n ∈ [1, 2, 4])
    (began : Began layout parts cells start vs) (regs : ∀ i : Reg, Puts vs (row i.toNat) (read r i))
    (h : s.within layout row t rs1 offset n store = some (all, d, hit, s')) :
    ∃ vs' v value a, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' d v ∧
      Hits vs' hit value ∧ all ≠ [] ∧ n.log2 + depthOf t.count ≤ 32 ∧
      Elements all parts start.regs cells a n store ∧
      (value = true → chosen v n.log2 (depthOf t.count) < all.length ∧
        a (chosen v n.log2 (depthOf t.count)) = read r rs1 + offset) := by
  unfold Paths.within at h
  cases ok : Nat.ble (n.log2 + depthOf t.count) 32 && Nat.ble 1 t.count with
  | false => rw [ok] at h; cases h
  | true =>
    rw [ok, Bool.cond_true] at h
    have ⟨few, pos⟩ := Bool.and_eq_true_iff.1 ok
    have few := Nat.le_of_ble_eq_true few
    have pos := Nat.le_of_ble_eq_true pos
    obtain ⟨all', found, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨length, elements⟩ := began.layout.elements hn found
    have some' : all' ≠ [] := fun e => by
      rw [e] at length
      exact absurd pos (Nat.not_le.2 (Nat.lt_succ_of_le (Nat.le_of_eq length.symm)))
    have power : 2 ^ n.log2 = n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> decide
    -- a number below the end of the table that is a multiple of `n` is where one of its numbers starts
    have reach {v : Word} (hv : read r rs1 + offset - (read start.regs t.reg + t.first) = v)
        (inside : v.toNat < t.count * n) (whole : v.toNat % 2 ^ n.log2 = 0) :
        chosen v n.log2 (depthOf t.count) < all'.length ∧
          read start.regs t.reg + t.first + .ofNat 32 (chosen v n.log2 (depthOf t.count) * n) = read r rs1 + offset := by
      rw [power] at whole
      have npos : 0 < n := power ▸ Nat.two_pow_pos _
      have less : v.toNat / n < t.count := (Nat.div_lt_iff_lt_mul npos).2 inside
      have number : chosen v n.log2 (depthOf t.count) = v.toNat / n := by
        rw [chosen, power, depthOf, Nat.mod_eq_of_lt (Nat.lt_trans less Nat.lt_log2_self)]
      rw [number]
      refine ⟨length ▸ less, ?_⟩
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole), BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hv,
        BitVec.add_comm, BitVec.sub_add_cancel]
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Sat.ready_eq] at h
    cases known : u.inside (u.row (scratch rs1).toNat) t.count n with
    | true =>
      rw [known, Bool.cond_true] at h
      cases h
      obtain ⟨vs1, r1, le1, sound1, fits1, two⟩ := behind_holds sound regs (began.row t.reg) hu
      have hd : Puts vs1 (u.row (scratch rs1).toNat) _ := fun rows hr => ((fits1 rows hr).row _).trans two
      have ⟨inside, whole⟩ := inside_holds (fits1 _ (starts_getD vs1)) hn pos few known
      rw [hd _ (starts_getD vs1)] at inside whole
      exact ⟨vs1, _, true, _, le1, sound1, rfl, hd, rfl, some', few, elements, fun _ => reach rfl inside whole⟩
    | false =>
      rw [known, Bool.cond_false] at h
      obtain ⟨⟨d', less, s1⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Sat.ready_eq] at h
      cases h
      obtain ⟨vs1, le1, sound1, same1, hd, hless⟩ := distance_holds sound regs (began.row t.reg) hs
      obtain ⟨vs2, le2, sound2, same2, hit⟩ :=
        zeros_holds sound1 hless hd (Nat.le_trans (Nat.le_add_right ..) few)
      refine ⟨vs2, _, _, _, le1.trans le2, sound2, same2.trans same1, hd.mono le2, hit, some', few, elements,
        fun yes => ?_⟩
      have ⟨inside, whole⟩ := Bool.and_eq_true_iff.1 yes
      refine reach rfl ?_ (of_decide_eq_true whole)
      rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat] at inside
      exact Nat.lt_of_lt_of_le inside (Nat.mod_le ..)

/--
What a run does at a load or store that has a table, if a number of the table is there, and the rows with its numbers
behind it.
-/
theorem Paths.lookup_holds {i : Instr} {hit : Option Lit} {row : Rows} {s' : Paths} {code : List Encoded}
    (sound : s.Sound vs course) (began : Began layout parts course.cells start vs)
    (hp : p.Holds vs course here now) (hd : code[p.index]?.bind Encoded.decode = some i)
    (h : s.lookup layout p i = some (hit, row, s')) :
    ∃ vs' now' value, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Hits vs' hit value ∧
      (∀ i < 32 + course.cells.length, Puts vs' (row i) (held course.cells now' i)) ∧
      (value = true → RV32.step code parts p.index now = some (.at (p.index + 1) now') ∧
        ∀ address, (∀ cell ∈ course.cells, cell.2 ≤ (address - cell.1).toNat) →
          now'.mem address = now.mem address) := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases i with
  | load op rd rs1 offset =>
    obtain ⟨⟨all, d, hit', s1⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
    have hn : op.size ∈ [1, 2, 4] := by cases op <;> decide
    obtain ⟨vs1, v, value, a, le1, sound1, same1, hdist, hhit, some, few, elements, yes⟩ :=
      within_holds sound hn began hp.reg hw
    obtain ⟨vs2, w, le2, sound2, same2, hz, hv⟩ := pick_holds (row := p.row) (mem := now.mem) sound1
      (by cases op <;> decide) few (fun i => (hp.reg i).mono le1) (fun i b m hi => (hp.cell hi).mono le1) hdist some elements
    simp only [Sat.ready_eq] at h
    obtain ⟨⟨row', s2⟩, hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨vs3, le3, sound3, same3, regs, others⟩ :=
      loaded_holds sound2 (fun i => (hp.reg i).mono (le1.trans le2)) hz hl
    have le := (le1.trans le2).trans le3
    refine ⟨vs3, ⟨write now.regs rd (op.extend w), now.mem⟩, value, le, sound3,
      same3.trans (same2.trans same1), hhit.mono (le2.trans le3), holds_rows regs fun i b m hi => ?_, fun on => ?_⟩
    · rw [others _ (Nat.le_add_right ..)]
      exact (hp.cell hi).mono le
    · have ⟨less, address⟩ := yes on
      have allowed := (elements _ _ (List.getElem?_eq_getElem less)).allowed
      rw [address] at allowed
      refine ⟨?_, fun _ _ => rfl⟩
      rw [hv less, address]
      simp [RV32.step, hd, allowed]
  | store op rs1 rs2 offset =>
    obtain ⟨⟨all, d, hit', s1⟩, hw, h⟩ := Option.map_eq_some_iff.1 h
    have hn : op.size ∈ [1, 2, 4] := by cases op <;> decide
    obtain ⟨vs1, v, value, a, le1, sound1, same1, hdist, hhit, some, few, elements, yes⟩ :=
      within_holds sound hn began hp.reg hw
    have always : Settles vs1 ⟨p.row 0, 0, false⟩ true :=
      ⟨Nat.zero_lt_succ _, fun rows hr => by
        have zero : rows (p.row 0) = 0#32 := (hp.reg 0#5).mono le1 rows hr
        rw [Lit.eval, zero]
        exact beq_iff_eq.2 (BitVec.getLsbD_zero ..)⟩
    obtain ⟨vs2, now', le2, sound2, same2, rows, -, hv⟩ := fill_holds sound1 (by cases op <;> decide) few
      (fun i hi => (hp.row i hi).mono le1) hdist ((hp.reg rs2).mono le1) always some elements
    cases h
    refine ⟨vs2, now', value, le1.trans le2, sound2, same2.trans same1, hhit.mono le2, rows, fun on => ?_⟩
    have ⟨less, address⟩ := yes on
    have element := elements _ _ (List.getElem?_eq_getElem less)
    have allowed := element.allowed
    have covers := element.covers
    rw [address] at allowed covers
    rw [hv less, address]
    exact ⟨by simp [RV32.step, hd, allowed, storeIf], fun b => covers.far⟩
  | _ => cases h

end Matchmark.Prove.Sat
