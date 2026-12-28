---
title: Define device events in Lean for code that talks to devices
milestone: 8
order: 10
status: open
needs: memory-in-claims
size: medium
touches: docs/design/devices.md, docs/design/README.md, tasks
check: tools/check.sh links tasks
---

## Goal

Reading a register of a device can give another number each time, and writing one does something in the world
outside. So comparing registers and memory at the end is not enough: such reads and writes are
[events](../docs/design/README.md#events). Write the exact definitions in a design page and in Lean.
[Milestone 8](../docs/roadmap.md#8-interrupts-and-devices) builds on them. The definitions give this meaning:

- A claim marks memory as `shared` if it can change at any time: the memory of a device, and memory that an
  interrupt handler or a device can change by itself, as with direct memory access (DMA).
- Every read of shared memory may give any value that the claim's conditions allow.
- Reads and writes of shared memory have the same address, size and value on both sides, in the same order. A
  read that is left out or two writes that are joined make a difference.
- An instruction that switches interrupts on or off is an event.
- Both sides have to produce the same events in the same order, whatever comes back from each, and end with
  the same results.
- A claim can say that a device answers: a certain bit is one after at most `n` reads.
- Timing is outside of every verdict.

## Done when

- `docs/design/devices.md` gives the exact definitions: how a claim marks shared memory, which runs behave the
  same, and how a claim writes down what is known about a device, such as that it answers.
- The definitions compile in Lean next to the [statement](../Matchmark/Trusted/Claim.lean), without changing
  it.
- They give the expected answer for three small pairs: `different` for two writes in the other order,
  `different` for a read that is left out, and, for a loop that waits until a bit is one, `equivalent` only if
  the claim says that the device answers.
- The page says how other projects do it, and what is not covered.
- New tasks cut the work into pieces for one sitting each.

## Notes

A loop that waits for a device may wait forever, and `equivalent` says that both sides return. That is why a
claim needs the condition that the device answers.

Others have done this: [a verified lightbulb](https://adam.chlipala.net/papers/LightbulbPLDI21/) with its drivers,
and [Islaris](https://www.cl.cam.ac.uk/~jp622/islaris.pdf), which also covers memory of devices and
the start of an interrupt handler.
