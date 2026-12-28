# Compiler arithmetic benchmark

Four C files and their matching JSON lists compare compiled RV32I code: `easy` keeps one example of
each of ten simple patterns; `choose` covers comparisons, selection and saturation; `bits` covers
bit operations and packing; `constants` covers arithmetic with constants, scaling and checksums.
The inputs and results are 32-bit values. The checked-in JSON records instruction words, compiler
options and registers allowed to differ. Return values, return addresses and callee-saved registers
must agree.

Functions named `name__way` are paired with each other; the builder chooses optimization levels
that give different instruction patterns beyond register choice and order. For a function with one
way, it chooses two levels with different instruction words. These are reasons to expect equivalence,
not proofs: neither the compiler nor the collection tool is trusted. A `different` verdict is a
settled answer that calls for investigation. Pairs are not selected by Matchmark's answers.

With a RISC-V bare-metal GCC and binutils on the path, rebuild all lists or name a list:

```sh
python3 tools/pairs.py build
python3 tools/pairs.py build easy
```

Use `python3 tools/stages.py --seconds 120 -- <command>` to inspect long-running comparison stages.

Use `lake env lean --run tools/clauses.lean CLAIM.json OUT.cnf` to export a solver question.

The builder uses `-march=rv32i -mabi=ilp32 -ffreestanding -ffunction-sections -mno-relax`
and optimization levels `-O1`, `-O2`, `-O3` and `-Os`. It rejects relocations, unsupported
instructions, calls and control flow outside the function. Compiler versions can change the words
or fail to produce a pair, so review the diff.

```sh
python3 tools/pairs.py try
python3 tools/pairs.py run --jobs 4
python3 tools/pairs.py run --only hash_1-O1-O2 --output one-result.md
```

`try` compares ways using a local C compiler, undefined-behavior sanitization, edge cases and one
million reproducible random inputs. It is a test, not a proof. `run` builds Matchmark first and
records [results](results.md); each comparison has a 120-second search limit and a 150-second
process limit. Times are elapsed wall-clock seconds, not portable performance guarantees. Pairs without
branches count for milestone 2; pairs with branches or jumps count for milestone 3.

`run` fails when a pair loses the verdict that `results.md` has for it. If no more than ten pairs miss their
verdict, each of them is asked once more with nothing else running, and the second answer counts. An error, a
timeout or the opposite verdict fails the run in any case. A run that misses a recorded verdict, such as a run of
a few pairs, leaves `results.md` as it is and writes `results-new.md`. If the change is wanted, for example because
a pair was removed, replace `results.md` with the new table.

The recorded run uses GitHub's machines, with four comparisons at a time. It settles 100 of 104
branch-free pairs and all 16 pairs with branches, each within 120 seconds. The other four, `div3` and
`rem3`, are correct divisions by three, but the SAT solver does not find a proof in time.
[The roadmap](../../docs/roadmap.md#2-settle-arithmetic) has the details.
