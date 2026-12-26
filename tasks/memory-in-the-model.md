---
title: Add memory to the processor model
milestone: 3
order: 80
status: done
needs: branches-in-the-model
size: medium
touches: Matchmark/Trusted/RV32.lean, Matchmark/Trusted/Claim.lean, Matchmark/Prove, Matchmark/Show.lean, Tests, Tests/data/decode.txt, tools/model_check.py, docs/model-check.md, docs/trusted-base.md
check: tools/check.sh
---

## Goal

Teach the model loads and stores: `lb`, `lbu`, `lh`, `lhu`, `lw`, `sb`, `sh` and `sw`. [The
design](../docs/design/beyond-straight-line.md#memory) has the rules. A claim cannot name memory yet: that is the next task,
`memory-in-claims`. So every load and store still gets no verdict.

## Done when

- A state is registers and memory, and `step` gets a list of the parts of memory that may be used: the first
  address, the size in bytes, and whether it may be written. It covers the eight instructions, with the
  lowest byte first and addresses that go around at 2^32.
- Not covered are: an access outside of all parts, one that is only half inside, a write to a part that may
  only be read, and an address that is not a multiple of the size. Tests try each of them.
- A load into `x0` changes nothing, but still needs an address that may be read.
- Claims hand over an empty list. All answers stay the same, and `unsupported-load` in the examples still is
  `unknown`.
- The comparison with objdump covers the new instructions, with at least 200 words for each and all bits
  of the offset. Running them in QEMU is the task `memory-against-qemu`.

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

All bytes of an access have to be in the same part. That is a decision: two parts that touch each other do not
count as one.

The offset of a store is split into two fields of the word.

The statement of a claim changes in one place only: a run starts in a state and no longer in registers alone.
The proofs in `Matchmark/Prove/` follow from that. No clause has to change.
