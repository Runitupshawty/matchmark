# Loops in step

Pairs of RV32I loops for the group `loops in step, pairs` in [`Tests/InStep.lean`](../../InStep.lean). Each folder has
the two assembler sources and the claim file with the assembled words (GCC 16.2.0, `-march=rv32i -mabi=ilp32`). The
left side of most pairs counts `a3` from 0 to `a1` and reads the word at `a0 + 4 * a3`; the right side moves a pointer.

Equal, and `compare` proves them `equivalent`:

| Pair | What differs from the loops of `examples/loops-in-step` |
|---|---|
| `other-registers` | Counter, sum and address in `t0` to `t3` on the left, sum and end in `a7` and `a6` on the right |
| `count-down` | The right side counts a copy of `a1` down to zero instead of comparing a pointer with an end |
| `bytes` | Steps of one byte with `lbu`, and no condition on `a0` |
| `halfwords` | Steps of two bytes with `lh`, which extends the sign |
| `double-sum` | The left adds each word shifted by one, the right adds it twice, so the rounds have 8 and 6 instructions |
| `copy` | Copies `a2` words from `a0` to `a1`, with a store in each round |
| `given-numbers` | Each round also adds the word at `a2`, and the claim says that this word is 7 |
| `absolute-sum` | Adds absolute values, with an `if` in each loop: the left skips a `neg`, the right adds or subtracts |
| `test-at-the-end` | The right side counts too, and jumps to a test at the end of its loop first |

Alike but not equal, and `compare` shows an input where they differ:

| Pair | The right side |
|---|---|
| `one-more` | goes one round more and adds the word behind the end |
| `first-left-out` | starts at the second word |
| `move-before-load` | moves the pointer before the load, so it reads the words one place further on |
| `absolute-wrong-way` | is that of `absolute-sum` with its branch the wrong way round |
| `only-zero` | tests at the end of the loop, so it reads one word when `a1` is 0 and agrees otherwise |

[`Tests/Rounds.lean`](../../Rounds.lean) proves the equal pairs without stores with the SAT solver. It also uses `registers-only`, two loops
that add up the numbers below `a1` without memory. Nothing bounds `a1` there, so almost every test run is too long to
take a statement from, and the test gives the statement.
