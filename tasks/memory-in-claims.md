---
title: Let a claim say which memory the code may use
milestone: 3
order: 85
status: done
needs: memory-in-the-model
size: medium
touches: Matchmark/Trusted/Claim.lean, Matchmark/Trusted/Challenge.lean, Matchmark/Prove, Tests/Judge.lean, docs/how-it-works.md, docs/trusted-base.md
check: tools/check.sh
---

## Goal

Give a claim a list of the parts of memory that the code may use, and compare memory at the end. [The
design](../docs/design/beyond-straight-line.md#memory) has the rules. Claim files, the search for differences and the proofs from the
solver come in later tasks.

## Done when

- A part has a register, a constant that is added to it, a size, and one of `read`, `write` and `scratch`. It
  starts at what the register holds when the code is entered.
- At the end, every byte of the parts that count has to be the same on both sides, also where such a part
  overlaps with scratch memory.
- The statement for the judge names the parts. A test shows that a proof for other parts is refused.
- Two tests with proofs written by hand try to get a wrong verdict: one leaves out a part that the code
  writes, and one calls it scratch memory. The first gets no verdict. The second gets one that names the
  scratch memory.
- Claims without memory get the same statement and the same answers as before.
- `docs/trusted-base.md` says what a verdict with memory leaves out: devices, other threads, interrupts,
  and code that changes itself.

## Notes

The simplest rule for the end is also the strictest one: a byte may differ only if it is in a `scratch` part and
in no other.

A `read` part cannot be written, so its bytes are the same anyway, unless it overlaps with another part.

Some input has to count, as before. An input is now registers and memory.
