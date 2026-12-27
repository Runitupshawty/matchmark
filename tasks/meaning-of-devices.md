---
title: Write down what the answers mean for code that talks to devices
milestone: 8
order: 10
status: open
needs: memory-in-claims
size: medium
touches: docs/design/devices.md, tasks
check: tools/check.sh links tasks
---

## Goal

Reading a register of a device can give another number each time, and writing one does something in the world
outside. So comparing registers and memory at the end is not enough. Write down what `equivalent` and `different`
mean for such code, before anybody builds it. The [roadmap](../docs/roadmap.md#8-interrupts-and-devices) has the
idea: both sides do the same reads and writes in the same order, whatever the device answers.

## Done when

- `docs/design/devices.md` says how a claim names the memory of a device, which behaviour counts as the same, and
  how a claim writes down what is known about the device.
- The definitions compile in Lean next to [today's statement](../Matchmark/Trusted/Claim.lean), without changing
  it.
- They give the answer that one expects for three small pairs: two writes in the other order, a read that is left
  out, and a loop that waits until a bit is one.
- The page says how other projects do it, and what is left out for now.
- New tasks cut the work into pieces for one sitting each.

## Notes

A loop that waits for a device may wait forever, and `equivalent` says that both sides return. So a claim needs a
way to say that the device answers at some time.

Others have done this: [a verified lightbulb](https://adam.chlipala.net/papers/LightbulbPLDI21/) with its drivers,
and [Islaris](https://www.cl.cam.ac.uk/~jp622/islaris.pdf), which also covers memory of devices and
the start of an interrupt handler. Interrupts themselves are a second step.
