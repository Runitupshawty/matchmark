---
title: Find differences in code with memory
milestone: 3
order: 110
status: open
needs: memory-in-claim-files, try-inputs-with-branches, unused-memory, conditions-about-addresses
size: medium
touches: Matchmark/Prove/Run.lean, Matchmark/Prove/Different.lean, Matchmark/Prove/Input.lean, Matchmark/Prove/Sat/Plan.lean, Matchmark/Certificate.lean, Matchmark/Cli.lean, Matchmark/Show.lean, Tests/Different.lean, Tests/Input.lean, docs/certificate.md, examples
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
- The example [clear-nine-of-ten](../examples/clear-nine-of-ten/) gets `different`.
- A loop through ten words that ends early at the first zero is followed for all ten rounds in the search for a
  proof, which learns the number of rounds from such inputs.
- A proof for one input takes at most 10 seconds on GitHub's machines.

## Notes

`runFor` in `Matchmark/Prove/Run.lean` runs without any parts of memory, so it stops at every load and store. It
needs the parts of the claim and the memory of the input. `differences` in `Matchmark/Cli.lean` runs the code
in the same way and has to change with it.

The test runs in `Matchmark/Prove/Sat/Plan.lean` have memory, and all of it is zero at the start.

Memory in an input can be a short list of addresses and bytes, with zero everywhere else. For a difference in
memory it is enough to name one address: the bytes differ there, and `Claim.mayDifferAt` does not hold.

Inputs where two parts overlap can be made from a run. Note the addresses that the code loads from and stores to
through each register. Then choose the second register so that one of its accesses falls on a store through the
first, and the other way round. A [tool for decompiled code][overlap] does this to find a store that was moved
across a load.

Loaded values are worth trying too. `Question.candidates` in `Matchmark/Prove/Different.lean` collects the
constants of the code, the limits in the conditions and what the code computes in its first steps, each with its
neighbours.

A pair from real code: `memccpy` copies bytes up to a given character. The versions of [diet libc][] and
[OpenBSD][] can differ if the character is not between 0 and 255, because only the second one cuts it to a byte.
Write the C code anew: these files belong to those projects.

[overlap]: https://github.com/var-flotsam/dread-decomp/blob/0c1de79ae2c2a0dcebbd9f7b79152a6aef3293c5/tools/equiv_test.py#L99-L104
[diet libc]: https://github.com/mattulbrich/llreve/blob/68cb958c1c02177fa0db1965a8afd879a97c2fc4/reve/examples/libc/memccpy_1_1.c
[OpenBSD]: https://github.com/mattulbrich/llreve/blob/68cb958c1c02177fa0db1965a8afd879a97c2fc4/reve/examples/libc/memccpy_1_2.c
