---
title: Make proofs about lookups in tables of 256 words smaller
milestone: 3
order: 133
status: open
needs: prove-known-memory
size: medium
touches: Matchmark/Prove/Sat, Tests/Tables.lean, docs/how-it-works.md, examples/crc32-table, docs/roadmap.md
check: tools/check.sh
---

## Goal

[crc32-table](../examples/crc32-table/) is CRC-32 of 0 to 4 bytes, bit by bit and with a table of 256 words. Its truth
is `equivalent` and the answer is `unknown`: the SAT solver finds that no input can differ, but Lean does not get
through the solver's steps in time. The cause is the size of the [table](../docs/how-it-works.md#tables). Proofs about
a lookup among 256 words should take little enough memory and time that this pair gets `equivalent`.

## Done when

- [crc32-table](../examples/crc32-table/) is `equivalent` with the search time that other examples have, and its
  `expected.json` has no `seconds`.
- No process of `matchmark compare` for it takes more than 4 GB of memory, so that GitHub's runners can check it.
- The pull request gives time and peak memory before and after, measured side by side.

## Notes

Peak memory of the largest process, and the time of `matchmark compare --fresh`, measured on one busy computer. Times
on an idle computer are shorter, so compare only numbers from the same run of measurements.

| Pair | Answer | Time | Memory |
|---|---|---|---|
| 256 given words that no instruction loads | `equivalent` | 83 s | 1.1 GB |
| `table[x & 255]` with the address calculated in two ways, no given words | `equivalent` | 226 s | 4.9 GB |
| one byte of CRC-32, 8 steps against one lookup among 256 given words | `equivalent` | 287 to 351 s | 9.1 GB |
| `crc32-table` with a table of 16 words and two lookups for each byte | `equivalent` | 178 s | 5.5 GB |
| `crc32-table`, 120 seconds of search | `unknown` | 124 to 457 s | up to 22 GB |
| `crc32-table`, 30 seconds of search | `unknown` | 34 s | 1.3 GB |

The given words alone are cheap. The lookup is not, and four of them that depend on each other are too much. For one
byte of CRC-32 the SAT solver needs 2 seconds and `lean` 32 seconds; most of the rest is the six proof checkers, one
after another. For `crc32-table` the solver needs 15 seconds, and `lean` is not done after 100 seconds.
`python3 tools/stages.py` shows the stages.
