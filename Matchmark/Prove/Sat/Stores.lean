/-
Copyright 2026 The Matchmark Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
import Matchmark.Prove.Sat.Values

/-!
# Memory behind stores

A layout has a row for each cell of memory. That needs a list of the cells, and a loop that stores at `x10 + 4 * k` has
none. Here memory is what it was at the start, and a list of the stores since then, each with a literal that says
whether the run did it.

A load behind them goes through the list from the oldest to the newest. A store that the run did not do, or that wrote
other bytes, changes nothing. One that wrote the same bytes gives its number. If only some of the bytes are the same,
nothing is known about what the load gets.

Some pairs differ only if two parts of memory share bytes. So a problem also has clauses for each condition that two
parts are `apart`: the second one starts so far behind the first that neither reaches into the other.

Two lists make the same memory if any byte is the same behind both. So the address of that byte is a row that can hold
anything, and the clauses say what is there. The two sides may store in another order, at other instructions, or with
other sizes.
-/

set_option autoImplicit false

namespace Matchmark.Prove.Sat

open RV32

/-- A store: a literal that says whether the run did it, the rows of its address and its number, and what it is. -/
structure Write where
  on : Lit
  address : Nat
  number : Nat
  op : Store
  deriving Repr

/-- Memory is `m` behind these stores, the newest first, if it was `first` before them. -/
def Stored (vs : List Word) (first : Mem) : List Write → Mem → Prop
  | [], m => m = first
  | x :: rest, m => ∃ before a v on, Stored vs first rest before ∧ Puts vs x.address a ∧ Puts vs x.number v ∧
      Settles vs x.on on ∧ m = if on then writeMem before a v x.op.size else before

theorem Stored.mono {vs vs' : List Word} {first m : Mem} {xs : List Write} (h : Stored vs first xs m)
    (le : vs <+: vs') : Stored vs' first xs m := by
  induction xs generalizing m with
  | nil => exact h
  | cons x rest ih =>
    obtain ⟨before, a, v, on, h1, h2, h3, h4, h5⟩ := h
    exact ⟨before, a, v, on, ih h1, h2.mono le, h3.mono le, h4.mono le, h5⟩

/-- The row of the number that a load of the same size gets from the bytes of `x`. -/
def Paths.stored (s : Paths) (base : Rows) (x : Write) : Option (Nat × Paths) :=
  match x.op with
  | .byte => s.calcImm base .and x.number 0xff#32
  | .half => s.calcImm base .and x.number 0xffff#32
  | .word => some (x.number, s)

/--
The row of what a load of `size` bytes from the address in row `a` gets behind the store `x`, if it gets the number in
row `before` without it.
-/
def Paths.past (s : Paths) (base : Rows) (a size before : Nat) (x : Write) : Option (Nat × Paths) :=
  (s.calc base .sub a x.address).bind fun (d, s) =>
  (s.calcImm base .add d (0#32 - .ofNat 32 x.op.size)).bind fun (e, s) =>
  (s.calcImm base .sltu e (.ofNat 32 (2 ^ 32 + 1 - x.op.size - size))).bind fun (far, s) =>
    let (near, s) := s.both x.on ⟨far, 0, false⟩
    let (other, s) := s.fresh
    bif x.op.size.beq size then
      (s.stored base x).map fun (number, s) =>
        let (same, s) := s.equal a x.address
        let (z, s) := s.choose same number other
        s.choose near z before
    else some (s.choose near other before)

/--
The two parts share no byte: the second begins `a.size` bytes or more behind the start of the first, and ends before it
comes round to it again. `base` has the registers at the start.
-/
def Paths.partsApart (s : Paths) (base : Rows) (a b : Part) : Option Paths :=
  bif Nat.blt 0 a.size && Nat.blt 0 b.size && Nat.ble (a.size + b.size) (2 ^ 32) then
    (s.calcImm base .add (base a.reg.toNat) a.offset).bind fun (x, s) =>
    (s.calcImm base .add (base b.reg.toNat) b.offset).bind fun (y, s) =>
    (s.calc base .sub y x).bind fun (d, s) =>
    (s.calcImm base .add d (0#32 - .ofNat 32 a.size)).bind fun (e, s) =>
    (s.calcImm base .sltu e (.ofNat 32 (2 ^ 32 + 1 - a.size - b.size))).map fun (far, s) => s.knowing far 1#32
  else some s

/-- What the conditions say about parts of memory that share no byte. -/
def Paths.allApart (s : Paths) (base : Rows) : List Cond → Option Paths
  | [] => some s
  | .apart a b :: rest => (s.partsApart base a b).bind (·.allApart base rest)
  | _ :: rest => s.allApart base rest

/-- The same behind all these stores, the newest first. -/
def Paths.behindAll (s : Paths) (base : Rows) (a size before : Nat) : List Write → Option (Nat × Paths)
  | [] => some (before, s)
  | x :: rest => (s.behindAll base a size before rest).bind fun (z, s) => s.past base a size z x

/-- The row of the byte at the address in row `z` behind the store `x`, if it is in row `before` without it. -/
def Paths.bytePast (s : Paths) (base : Rows) (z before : Nat) (x : Write) : Option (Nat × Paths) :=
  (s.calc base .sub z x.address).bind fun (d, s) =>
  (s.calcImm base .sltu d (.ofNat 32 x.op.size)).bind fun (inside, s) =>
  (s.calcImm base .sll d 3#32).bind fun (shift, s) =>
  (s.calc base .srl x.number shift).bind fun (moved, s) =>
  (s.calcImm base .and moved 0xff#32).map fun (byte, s) =>
    let (on, s) := s.both x.on ⟨inside, 0, true⟩
    s.choose on byte before

/-- The same behind all these stores, the newest first. -/
def Paths.byteBehind (s : Paths) (base : Rows) (z before : Nat) : List Write → Option (Nat × Paths)
  | [] => some (before, s)
  | x :: rest => (s.byteBehind base z before rest).bind fun (w, s) => s.bytePast base z w x

/--
Two rows that hold the same for every address if memory is the same behind both lists of stores. Without stores they are
one row.
-/
def Paths.memories (s : Paths) (base : Rows) (left right : List Write) : Option (Nat × Nat × Paths) :=
  bif left.isEmpty && right.isEmpty then some (base 0, base 0, s) else
    let (z, s) := s.fresh
    let (before, s) := s.fresh
    (s.byteBehind base z before left).bind fun (x, s) =>
    (s.byteBehind base z before right).map fun (y, s) => (x, y, s)

section

variable {s s' : Paths} {vs : List Word} {course : Course} {base : Rows} {r : Regs}

theorem Store.size_cases (op : Store) : op.size = 1 ∨ op.size = 2 ∨ op.size = 4 := by cases op <;> simp [Store.size]

/-- The result of `sltu`, as a literal. -/
theorem less_settles {z : Nat} {a b : Word} (h : Puts vs z (Op.eval .sltu a b)) : Settles vs ⟨z, 0, true⟩ (a.ult b) :=
  ⟨Nat.zero_lt_succ _, fun rows hr => by rw [Lit.eval, h rows hr, Op.eval]; cases a.ult b <;> simp⟩

theorem Paths.stored_holds {x : Write} {z : Nat} {v : Word} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hv : Puts vs x.number v)
    (h : s.stored base x = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      ∀ (m : Mem) (a : Word), Puts vs' z (readMem (writeMem m a v x.op.size) a x.op.size) := by
  obtain ⟨on, address, number, op⟩ := x
  cases op with
  | byte =>
    obtain ⟨vs', le, sound', places, hz⟩ := calcImm_holds sound regs hv h
    exact ⟨vs', le, sound', places, fun m a => by rw [Store.size, read_write_one]; exact hz⟩
  | half =>
    obtain ⟨vs', le, sound', places, hz⟩ := calcImm_holds sound regs hv h
    exact ⟨vs', le, sound', places, fun m a => by rw [Store.size, read_write_two]; exact hz⟩
  | word =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound, rfl, fun m a => by rw [Store.size, read_write_four]; exact hv⟩

/-- `m` bytes from `a` on and `n` from `b` on have none in common if the literal of `Paths.past` says so. -/
theorem apart_of_far {a b : Word} {m n : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 4) (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (h : (b - a + (0#32 - .ofNat 32 m)).ult (.ofNat 32 (2 ^ 32 + 1 - m - n)) = true) :
    n ≤ (a - b).toNat ∧ m ≤ (b - a).toNat := by
  have h := of_decide_eq_true h
  rw [show a - b = 0#32 - (b - a) by bv_omega]
  generalize b - a = d at *
  rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> bv_omega

theorem far_of_apart {a b : Region} (ha : 0 < a.size) (hb : 0 < b.size) (small : a.size + b.size ≤ 2 ^ 32)
    (h : ∀ address, ¬ (a.Has address 1 ∧ b.Has address 1)) :
    (b.base - a.base + (0#32 - .ofNat 32 a.size)).ult (.ofNat 32 (2 ^ 32 + 1 - a.size - b.size)) = true := by
  have first := h a.base
  have second := h b.base
  simp only [Region.Has, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add] at first second
  have first : b.size ≤ (a.base - b.base).toNat := by omega
  have second : a.size ≤ (b.base - a.base).toNat := by omega
  rw [show a.base - b.base = 0#32 - (b.base - a.base) by bv_omega] at first
  generalize b.base - a.base = d at *
  generalize a.size = m at *
  generalize b.size = n at *
  simp only [BitVec.ult, decide_eq_true_eq]
  bv_omega

theorem Paths.partsApart_holds {a b : Part} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (holds : (Cond.apart a b).Holds r)
    (h : s.partsApart base a b = some s') : ∃ vs', vs <+: vs' ∧ s'.Sound vs' course := by
  unfold Paths.partsApart at h
  cases sizes : Nat.blt 0 a.size && Nat.blt 0 b.size && Nat.ble (a.size + b.size) (2 ^ 32) with
  | false =>
    rw [sizes, Bool.cond_false] at h
    cases h
    exact ⟨vs, List.prefix_rfl, sound⟩
  | true =>
    rw [sizes, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at sizes
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, s1⟩, h1, ⟨y, s2⟩, h2, ⟨d, s3⟩, h3, ⟨e, s4⟩, h4, ⟨far, s5⟩, h5, eq⟩ := h
    cases eq
    obtain ⟨vs1, le1, sound1, -, hx⟩ := calcImm_holds sound regs (regs a.reg) h1
    obtain ⟨vs2, le2, sound2, -, hy⟩ := calcImm_holds sound1 (fun i => (regs i).mono le1) ((regs b.reg).mono le1) h2
    have up2 := le1.trans le2
    obtain ⟨vs3, le3, sound3, -, hd⟩ := calc_holds sound2 (fun i => (regs i).mono up2) hy (hx.mono le2) h3
    have up3 := up2.trans le3
    obtain ⟨vs4, le4, sound4, -, he⟩ := calcImm_holds sound3 (fun i => (regs i).mono up3) hd h4
    have up4 := up3.trans le4
    obtain ⟨vs5, le5, sound5, -, hfar⟩ := calcImm_holds sound4 (fun i => (regs i).mono up4) he h5
    have less := far_of_apart (a := a.region r) (b := b.region r) sizes.1.1 sizes.1.2 sizes.2 holds
    simp only [Part.region] at less
    simp only [Op.eval, less] at hfar
    exact ⟨vs5, up4.trans le5, knowing_holds sound5 (by simpa using hfar)⟩

theorem Paths.allApart_holds {conds : List Cond} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (holds : ∀ cond ∈ conds, cond.Holds r)
    (h : s.allApart base conds = some s') : ∃ vs', vs <+: vs' ∧ s'.Sound vs' course := by
  induction conds generalizing s vs with
  | nil =>
    cases h
    exact ⟨vs, List.prefix_rfl, sound⟩
  | cons cond rest ih =>
    have later := fun c hc => holds c (.tail _ hc)
    cases cond with
    | apart a b =>
      obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨vs1, le1, sound1⟩ := partsApart_holds sound regs (holds _ (.head _)) h1
      obtain ⟨vs2, le2, sound2⟩ := ih sound1 (fun i => (regs i).mono le1) later h2
      exact ⟨vs2, le1.trans le2, sound2⟩
    | _ => exact ih sound regs later h

theorem Paths.past_holds {x : Write} {a before z size : Nat} {b w v : Word} {on : Bool} {m : Mem}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i))
    (hsize : size = 1 ∨ size = 2 ∨ size = 4) (ha : Puts vs a b) (hw : Puts vs x.address w) (hv : Puts vs x.number v)
    (hon : Settles vs x.on on) (hb : Puts vs before (readMem m b size))
    (h : s.past base a size before x = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      Puts vs' z (readMem (if on then writeMem m w v x.op.size else m) b size) := by
  simp only [Paths.past, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, s1⟩, h1, ⟨e, s2⟩, h2, ⟨far, s3⟩, h3, h⟩ := h
  obtain ⟨vs1, le1, sound1, places1, hd⟩ := calc_holds sound regs ha hw h1
  obtain ⟨vs2, le2, sound2, places2, he⟩ := calcImm_holds sound1 (fun i => (regs i).mono le1) hd h2
  obtain ⟨vs3, le3, sound3, places3, hf⟩ :=
    calcImm_holds sound2 (fun i => (regs i).mono (le1.trans le2)) he h3
  have le := le1.trans (le2.trans le3)
  have hfar : Settles vs3 ⟨far, 0, false⟩ _ := (less_settles hf).flip
  obtain ⟨vs4, le4, sound4, places4, hnear⟩ := both_holds sound3 (hon.mono le) hfar
  let there := readMem (writeMem m w v x.op.size) b size
  obtain ⟨sound5, places5, hother⟩ := fresh_holds sound4 there
  have le5 : vs4 <+: vs4 ++ [there] := List.prefix_append ..
  have result {near : Bool} (hn : near = (on && !(Op.eval .add (Op.eval .sub b w) (0#32 - .ofNat 32 x.op.size)).ult
      (.ofNat 32 (2 ^ 32 + 1 - x.op.size - size)))) :
      (if near then there else readMem m b size) =
        readMem (if on then writeMem m w v x.op.size else m) b size := by
    subst hn
    cases on with
    | false => rfl
    | true =>
      cases hult : (Op.eval .add (Op.eval .sub b w) (0#32 - .ofNat 32 x.op.size)).ult
          (.ofNat 32 (2 ^ 32 + 1 - x.op.size - size)) with
      | false => rfl
      | true =>
        have ⟨h1, h2⟩ := apart_of_far (Store.size_cases x.op) hsize hult
        exact (read_write_apart m v h1 h2).symm
  cases same : x.op.size.beq size with
  | false =>
    rw [same] at h
    have h := Option.some.inj h
    dsimp only at h
    obtain ⟨vs6, le6, sound6, places6, hz⟩ :=
      choose_holds sound5 (hnear.mono le5) hother (hb.mono (le.trans (le4.trans le5)))
    rw [h] at sound6 places6 hz
    refine ⟨vs6, le.trans (le4.trans (le5.trans le6)), sound6, ?_, ?_⟩
    · rw [places6, places5, places4, places3, places2, places1]
    · rwa [result rfl] at hz
  | true =>
    rw [same] at h
    have same := Nat.eq_of_beq_eq_true same
    obtain ⟨⟨number, s6⟩, h6, h⟩ := Option.map_eq_some_iff.1 h
    have le' := le.trans (le4.trans le5)
    obtain ⟨vs6, le6, sound6, places6, hnumber⟩ :=
      stored_holds sound5 (fun i => (regs i).mono le') (hv.mono le') h6
    have le'' := le'.trans le6
    obtain ⟨vs7, le7, sound7, places7, hsame⟩ := equal_holds sound6 (ha.mono le'') (hw.mono le'')
    obtain ⟨vs8, le8, sound8, places8, hchosen⟩ :=
      choose_holds sound7 hsame ((hnumber m w).mono le7) (hother.mono (le6.trans le7))
    have up := le7.trans le8
    obtain ⟨vs9, le9, sound9, places9, hz⟩ :=
      choose_holds sound8 (hnear.mono (le5.trans (le6.trans up))) hchosen (hb.mono (le''.trans up))
    dsimp only at h
    rw [h] at sound9 places9 hz
    refine ⟨vs9, le''.trans (up.trans le9), sound9, ?_, ?_⟩
    · rw [places9, places8, places7, places6, places5, places4, places3, places2, places1]
    · have inner : (if decide (b = w) then readMem (writeMem m w v x.op.size) w x.op.size else there) = there := by
        by_cases eq : b = w
        · subst eq
          simp only [decide_true, ite_true, there, same]
        · simp [eq]
      rw [inner, result rfl] at hz
      exact hz

theorem Paths.behindAll_holds {xs : List Write} {a before z size : Nat} {b : Word} {first m : Mem}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i))
    (hsize : size = 1 ∨ size = 2 ∨ size = 4) (ha : Puts vs a b) (hb : Puts vs before (readMem first b size))
    (stores : Stored vs first xs m) (h : s.behindAll base a size before xs = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z (readMem m b size) := by
  induction xs generalizing m z s' with
  | nil =>
    cases h
    cases stores
    exact ⟨vs, List.prefix_rfl, sound, rfl, hb⟩
  | cons x rest ih =>
    obtain ⟨m1, w, v, on, hrest, hw, hv, hon, rfl⟩ := stores
    obtain ⟨⟨y, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs1, le1, sound1, places1, hy⟩ := ih hrest h1
    obtain ⟨vs2, le2, sound2, places2, hz⟩ := past_holds sound1 (fun i => (regs i).mono le1) hsize (ha.mono le1)
      (hw.mono le1) (hv.mono le1) (hon.mono le1) hy h
    exact ⟨vs2, le1.trans le2, sound2, places2.trans places1, hz⟩

/-- The byte that the rows of `Paths.bytePast` get out of a number is the one that the store writes. -/
theorem byte_moved {v d : Word} (h : d.toNat < 4) :
    Op.eval .and (Op.eval .srl v (Op.eval .sll d 3#32)) 0xff#32 = byteOf v d.toNat := by
  obtain ⟨n, lt, rfl⟩ : ∃ n, n < 4 ∧ d = .ofNat 32 n := ⟨d.toNat, h, by simp⟩
  rcases n with _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem Paths.bytePast_holds {x : Write} {a before z : Nat} {b w v : Word} {on : Bool} {m : Mem}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (ha : Puts vs a b)
    (hw : Puts vs x.address w) (hv : Puts vs x.number v) (hon : Settles vs x.on on)
    (hb : Puts vs before ((m b).setWidth 32)) (h : s.bytePast base a before x = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧
      Puts vs' z (((if on then writeMem m w v x.op.size else m) b).setWidth 32) := by
  simp only [Paths.bytePast, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨d, s1⟩, h1, ⟨inside, s2⟩, h2, ⟨shift, s3⟩, h3, ⟨moved, s4⟩, h4, ⟨byte, s5⟩, h5, h⟩ := h
  obtain ⟨vs1, le1, sound1, places1, hd⟩ := calc_holds sound regs ha hw h1
  obtain ⟨vs2, le2, sound2, places2, hi⟩ := calcImm_holds sound1 (fun i => (regs i).mono le1) hd h2
  have up2 := le1.trans le2
  obtain ⟨vs3, le3, sound3, places3, hs⟩ := calcImm_holds sound2 (fun i => (regs i).mono up2) (hd.mono le2) h3
  have up3 := up2.trans le3
  obtain ⟨vs4, le4, sound4, places4, hm⟩ := calc_holds sound3 (fun i => (regs i).mono up3) (hv.mono up3) hs h4
  have up4 := up3.trans le4
  obtain ⟨vs5, le5, sound5, places5, hbyte⟩ := calcImm_holds sound4 (fun i => (regs i).mono up4) hm h5
  have up5 := up4.trans le5
  obtain ⟨vs6, le6, sound6, places6, hboth⟩ :=
    both_holds sound5 (hon.mono up5) ((less_settles hi).mono (le3.trans (le4.trans le5)))
  obtain ⟨vs7, le7, sound7, places7, hz⟩ :=
    choose_holds sound6 hboth (hbyte.mono le6) (hb.mono (up5.trans le6))
  dsimp only at h
  rw [h] at sound7 places7 hz
  refine ⟨vs7, up5.trans (le6.trans le7), sound7, ?_, ?_⟩
  · rw [places7, places6, places5, places4, places3, places2, places1]
  · have size : x.op.size ≤ 4 := by rcases Store.size_cases x.op with h | h | h <;> omega
    have number : (BitVec.ofNat 32 x.op.size).toNat = x.op.size := by
      rcases Store.size_cases x.op with h | h | h <;> rw [h] <;> rfl
    have at_b : b = w + .ofNat 32 (b - w).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    suffices same : (if (on && (Op.eval .sub b w).ult (.ofNat 32 x.op.size)) = true then
        Op.eval .and (Op.eval .srl v (Op.eval .sll (Op.eval .sub b w) 3#32)) 0xff#32 else (m b).setWidth 32) =
        ((if on then writeMem m w v x.op.size else m) b).setWidth 32 by
      rwa [same] at hz
    cases on with
    | false => rfl
    | true =>
      rw [Bool.true_and, ite_eq_left rfl]
      by_cases lt : (b - w).toNat < x.op.size
      · have ult : (Op.eval .sub b w).ult (.ofNat 32 x.op.size) = true := by
          rw [BitVec.ult, number]
          exact decide_eq_true lt
        rw [ite_eq_left ult, byte_moved (d := Op.eval .sub b w) (Nat.lt_of_lt_of_le lt size)]
        conv => rhs; rw [at_b]
        exact (write_byte m w v size lt).symm
      · have ult : (Op.eval .sub b w).ult (.ofNat 32 x.op.size) = false := by
          rw [BitVec.ult, number]
          exact decide_eq_false lt
        rw [ult, ite_eq_right Bool.false_ne_true, write_other m w v b _ fun k hk => ne_of_far (Nat.le_of_not_lt lt) hk]

theorem Paths.byteBehind_holds {xs : List Write} {a before z : Nat} {b : Word} {first m : Mem}
    (sound : s.Sound vs course) (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (ha : Puts vs a b)
    (hb : Puts vs before ((first b).setWidth 32)) (stores : Stored vs first xs m)
    (h : s.byteBehind base a before xs = some (z, s')) :
    ∃ vs', vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' z ((m b).setWidth 32) := by
  induction xs generalizing m z s' with
  | nil =>
    cases h
    cases stores
    exact ⟨vs, List.prefix_rfl, sound, rfl, hb⟩
  | cons x rest ih =>
    obtain ⟨m1, w, v, on, hrest, hw, hv, hon, rfl⟩ := stores
    obtain ⟨⟨y, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs1, le1, sound1, places1, hy⟩ := ih hrest h1
    obtain ⟨vs2, le2, sound2, places2, hz⟩ := bytePast_holds sound1 (fun i => (regs i).mono le1) (ha.mono le1)
      (hw.mono le1) (hv.mono le1) (hon.mono le1) hy h
    exact ⟨vs2, le1.trans le2, sound2, places2.trans places1, hz⟩

/-- For every address there are numbers in the rows with which the two rows hold the byte behind each list. -/
theorem Paths.memories_holds {left right : List Write} {x y : Nat} {first m m' : Mem} (sound : s.Sound vs course)
    (regs : ∀ i : Reg, Puts vs (base i.toNat) (read r i)) (hleft : Stored vs first left m)
    (hright : Stored vs first right m') (h : s.memories base left right = some (x, y, s')) (b : Word) :
    ∃ vs' v w, vs <+: vs' ∧ s'.Sound vs' course ∧ s'.places = s.places ∧ Puts vs' x v ∧ Puts vs' y w ∧
      (v = w → m b = m' b) := by
  unfold Paths.memories at h
  cases empty : left.isEmpty && right.isEmpty with
  | true =>
    rw [empty] at h
    cases h
    rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at empty
    obtain ⟨rfl, rfl⟩ := empty
    cases hleft
    cases hright
    exact ⟨vs, _, _, List.prefix_rfl, sound, rfl, regs 0#5, regs 0#5, fun _ => rfl⟩
  | false =>
    rw [empty] at h
    simp only [Bool.cond_false, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨x', s3⟩, h3, ⟨y', s4⟩, h4, h⟩ := h
    cases h
    obtain ⟨sound1, places1, hz⟩ := fresh_holds sound b
    obtain ⟨sound2, places2, hbefore⟩ := fresh_holds sound1 ((first b).setWidth 32)
    have le1 : vs <+: vs ++ [b] := List.prefix_append ..
    have le2 : vs ++ [b] <+: vs ++ [b] ++ [(first b).setWidth 32] := List.prefix_append ..
    have up := le1.trans le2
    obtain ⟨vs3, le3, sound3, places3, hx⟩ :=
      byteBehind_holds sound2 (fun i => (regs i).mono up) (hz.mono le2) hbefore (hleft.mono up) h3
    obtain ⟨vs4, le4, sound4, places4, hy⟩ := byteBehind_holds sound3 (fun i => (regs i).mono (up.trans le3))
      (hz.mono (le2.trans le3)) (hbefore.mono le3) (hright.mono (up.trans le3)) h4
    refine ⟨vs4, _, _, up.trans (le3.trans le4), sound4, ?_, hx.mono le4, hy, fun same => ?_⟩
    · rw [places4, places3, places2, places1]
    · have := congrArg (BitVec.setWidth 8) same
      simpa using this

end

end Matchmark.Prove.Sat
