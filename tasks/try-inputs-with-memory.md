---
title: Find differences in code with memory
milestone: 3
order: 110
status: open
needs: memory-in-claim-files, try-inputs-with-branches, unused-memory, conditions-about-addresses
size: medium
touches: Matchmark/Prove/Run.lean, Matchmark/Prove/Different.lean, Matchmark/Prove/Input.lean, Matchmark/Certificate.lean, Matchmark/Cli.lean, Matchmark/Show.lean, Tests/Different.lean, Tests/Input.lean, docs/certificate.md, examples
check: tools/check.sh
---

## Goal

The search for a difference should try inputs with memory: what the registers hold, and what the parts of
memory that the claim names hold.

## Done when

- A function that adds up a buffer and one that leaves out the last element get `different`. The answer and
  the certificate show the registers and the bytes of memory that matter, made as simple as possible.
- Inputs meet the conditions, also `multipleOf` and `apart`. If parts may overlap, inputs where they do are
  tried too: a copy that is only right for separate buffers gets `different` without the condition `apart`.
- Two stores to different addresses in the other order get `different` if the addresses may be the same.
- A proof for one input takes at most 10 seconds on GitHub's machines.

## Notes

`runFor` in `Matchmark/Prove/Run.lean` runs without any parts of memory, so it stops at every load and store. It
needs the parts of the claim and the memory of the input. `differences` in `Matchmark/Cli.lean` runs the code
in the same way and has to change with it.

Memory in an input can be a short list of addresses and bytes, with zero everywhere else. For a difference in
memory it is enough to name one address: the bytes differ there, and `Claim.mayDifferAt` does not hold.
