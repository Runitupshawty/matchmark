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
| `two-by-four` | The left adds two words in a round and the right four, both count `a1` down, and it is a multiple of 4 |
| `copy-two` | Copies `a2` words, one in a round on the left and two on the right, and `a2` is a multiple of 2 |
| `absolute-two` | Adds absolute values, two in a round on the right, with an `if` in both loops, and `a1` is a multiple of 2 |
| `pointers-apart` | One pointer moves from the first word to the end, the other from the end to the first word |
| `taken-away` | The same, and both take the words away from what `a2` holds at the start |
| `rare-word` | The left also sets `a6` if one of the words is `0x12345000`, which no test run comes across |

In these, a branch in front of the loop returns if `a1` is 0, and the loop tests at its end, as a compiler writes it:

| Pair | The two sides |
|---|---|
| `check-and-test-first` | GCC's code for a sum of words with `-O2` and with `-Os`, which tests at the start of its loop |
| `check-backward` | A sum from the last word to the first, and the `-O2` code |
| `check-two` | The `-O2` code, and a loop that adds two words in a round, and `a1` is a multiple of 2 |
| `check-counts-sevens` | GCC's code with `-O1` and `-O2` for the number of words equal to 7, which no test run comes across |

Alike but not equal, and `compare` shows an input where they differ:

| Pair | The right side |
|---|---|
| `one-more` | goes one round more and adds the word behind the end |
| `first-left-out` | starts at the second word |
| `move-before-load` | moves the pointer before the load, so it reads the words one place further on |
| `absolute-wrong-way` | is that of `absolute-sum` with its branch the wrong way round |
| `only-zero` | tests at the end of the loop, so it reads one word when `a1` is 0 and agrees otherwise |
| `odd-length` | adds two words in a round, and nothing says that `a1` is even |
| `second-word-twice` | adds two words in a round, but reads the first one twice |
| `rare-word-counts` | does not add 1 if one of the words is `0x12345000`, as the left one of `rare-word` does here |
| `check-returns-one` | returns 1 instead of 0 if there are no words |
| `check-first-left-out` | moves its pointer to the second word before the first round |

In `check-left-out`, the right side is the `-O2` code of `check-and-test-first` without the check. It does not stop
before 2^30 rounds if `a1` is 0. `compare` says `unknown`.

[`Tests/Rounds.lean`](../../Rounds.lean) proves the equal pairs without stores with the SAT solver. It also uses `registers-only`, two loops
that add up the numbers below `a1` without memory. Nothing bounds `a1` there, so almost every test run is too long to
take a statement from, and the test gives the statement.
