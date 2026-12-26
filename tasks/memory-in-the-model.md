---
title: Add memory to the processor model
milestone: 3
order: 80
status: open
needs: branches-in-the-model
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/Claim.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Prove, Matchmark/Show.lean, Tests, docs/how-it-works.md, docs/model-check.md, docs/trusted-base.md
check: tools/check.sh
---

## Goal

Teach the model loads and stores: `lb`, `lbu`, `lh`, `lhu`, `lw`, `sb`, `sh` and `sw`. A claim gets a list of
the parts of memory that the code may use. [The design](../docs/design/beyond-straight-line.md#memory) has the rules. Claim files and the
search come in later tasks.

## Done when

- A state is registers and memory. `step` covers the eight instructions, with the lowest byte first and
  addresses that go around at 2^32.
- An access outside of the parts that the claim names, a write to one that may only be read, and an
  address that is not a multiple of the size are not covered.
- `Claim.Agree` compares every byte of the parts that are compared, also where they overlap with
  scratch memory.
- The statement for the judge names the parts, and a test shows that a proof for other parts is refused.
- Tests try to get a wrong verdict by leaving out a part that the code writes, and by calling one
  scratch memory. The first gets no verdict. The second gets one that names the scratch memory.
- Existing claims get the same answers.

## Notes

These have been tried out and compile. A number that `writeMem` stores comes back from `readMem`:

```lean
abbrev Mem := Word → BitVec 8

/-- All `n` bytes from `a` on are in the part of memory. -/
def Region.Has (g : Region) (a : Word) (n : Nat) : Prop := (a - g.base).toNat + n ≤ g.size

/-- The number in `n` bytes from `a` on, lowest byte first. -/
def readMem (m : Mem) (a : Word) : Nat → Word
  | 0 => 0#32
  | n + 1 => (readMem m (a + 1#32) n) <<< 8 ||| (m a).setWidth 32

def writeMem (m : Mem) (a : Word) (v : Word) : Nat → Mem
  | 0 => m
  | n + 1 => fun b => if b = a then v.setWidth 8 else writeMem m (a + 1#32) (v >>> 8) n b
```

In a claim, the start of a part is a register at the time when the code is entered, plus a constant.

The offset of a store is split into two fields of the word. Loads into `x0` still have to be allowed.
