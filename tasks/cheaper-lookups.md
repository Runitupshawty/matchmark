---
title: Make lookups in tables cheaper for Lean's kernel
milestone: 3
order: 127
status: done
needs: sums-with-one-base
size: small
touches: Matchmark/Prove/Sat/Index.lean, Matchmark/Prove/Sat/Check.lean, docs/how-it-works.md
check: tools/check.sh
---

## Goal

Proofs about long loops should take less time. Lean's kernel follows a loop round by round, and in each step it
looks up rows, known numbers and earlier results in [tables](../Matchmark/Prove/Sat/Index.lean). These lookups are
about half of what it does. For a loop that moves a pointer 1,000 times that takes 13 seconds on a fast
computer, and the checkers that recheck the proof do the same work again.

## Done when

- For the program in the notes, Lean's kernel needs at most 75 percent of the time that it needed before. Both
  times are from the same computer, measured side by side, and stand in the pull request.
- Every claim in `examples/` and `benchmarks/` gets exactly the same clauses as before.
- The theorems in `Index.lean` that other files use say the same as before.
- `docs/how-it-works.md` says in which form a definition is cheap for the kernel.

## Notes

`Index.get` and `Index.add` are written with `match`, `bif`, `%` and `/`. For each of the eight levels of a table
the kernel unfolds about ten definitions, such as `Index.casesOn`, `Index.get.match_1`, `cond` and `HMod.hMod`.
Written with `Index.rec`, `Bool.rec`, `Nat.beq`, `Nat.mod` and `Nat.div`, a level takes two:

```lean
noncomputable def get (t : Index α) : (number : Nat) → List α :=
  Index.rec (motive := fun _ => Nat → List α) (fun all _ => all)
    (fun _ _ even odd number =>
      Bool.rec (odd (Nat.div number 2)) (even (Nat.div number 2)) (Nat.beq (Nat.mod number 2) 0)) t
```

This form of `get` and `add` alone brings 13.1 seconds down to 9.6. Lean does not compile recursors. So the
definitions of now stay for compiled code, and a `@[csimp]` theorem says that both are equal.
`runFor_eq_runFast` in `Matchmark/Prove/Run.lean` is an example.

After that, most of the work is in lists, such as `List.find?`, `++` and `List.map`.

This file, run with `lake env lean FILE`, shows how often the kernel unfolds each definition. The loop has 1,000
rounds:

```lean
import Matchmark.Prove.Sat.Check
open Matchmark Matchmark.Prove

def words (code : List Nat) : List RV32.Encoded := code.map fun n => .word (.ofNat 32 n)

/-- `lui t0, 1; addi t0, t0, -96; add a1, a0, t0; 1: addi a0, a0, 4; bne a0, a1, 1b; ret` and the sum alone -/
def loop : Claim where
  left := words [0x000012b7, 0xfa028293, 0x005505b3, 0x00450513, 0xfeb51ee3, 0x00008067]
  right := words [0x000012b7, 0xfa028293, 0x00550533, 0x00008067]
  assume := []
  mayDiffer := [11#5, 5#5]

def size : Option Sat.Problem → Nat
  | none => 0
  | some p => p.families.length + p.known.length

set_option diagnostics true
set_option diagnostics.threshold 2000
theorem evaluated : Nat.ble 1 (size (Sat.problem loop [] [5000] [5000])) = true := by decide +kernel
```
