# Compiler arithmetic benchmark

These 100 questions compare two versions of each of 100 small C functions. Each function was written
for this benchmark. They use unsigned 32-bit arithmetic, so overflow wraps around. They exercise bit
operations, rounding, clamping a signed input to zero before adding a mix, byte rearrangement, checksums, hashes, fixed-point scaling, field packing and
unpacking, and comparisons. Some other natural clamping expressions compiled to branches or identical
code at the tested optimization levels and are excluded.

**These pairs are easy.** The functions follow ten patterns with other numbers in them. In all 100
pairs, both sides have the same instructions, only in another order or with other registers. So the
results say that Matchmark copes with that. They do not say how it does on code that a compiler really
changed. The task [`varied-compiler-pairs`](../../tasks/varied-compiler-pairs.md) extends them.

`easy.json` and `choose.json` records the instruction words, registers that may differ, compiler version and options.
The caller may rely on the return value in `a0`, the return address and the callee-saved registers;
the other argument and temporary registers may differ. Pairs may come from different ways of writing one function.
That is a reason to expect equivalence, not a proof: the compiler and this collection tool are not
part of Matchmark's trusted base. A `different` result is a settled answer and warrants investigation.

Rebuild with a RISC-V bare-metal GCC and binutils on the path:

```sh
python3 tools/pairs.py build
```

The builder compiles with `-march=rv32i -mabi=ilp32 -ffreestanding -ffunction-sections` at `-O1`,
`-O2`, `-O3` and `-Os`. It inspects each function's section with `objdump -dr`, rejects relocations
and unsupported instructions, calls, and control flow outside the function. Two named ways must differ beyond register choices and instruction order; single ways are compared at two optimization levels. Compiler versions can produce different words or fail to produce a
pair; check the diff after rebuilding. No pair is chosen based on Matchmark's answer.

Build Matchmark and measure the checked-in pairs:

```sh
python3 tools/pairs.py try choose
python3 tools/pairs.py run choose --jobs 4
python3 tools/pairs.py run --only hash_1-O1-O2 --output one-result.md
```

The checked-in [results.md](results.md) records the run on 2026-12-25. All 100 pairs settled
within 120 seconds on that run; this alone does not complete the roadmap milestone. The tool asks at most four questions concurrently,
with a 120-second search limit and a separate 150-second process limit per question. It records
`unknown` and its reason; a timeout or a process error is reported separately and makes the command
fail. Times are elapsed wall-clock seconds on the machine running the benchmark, not portable
performance guarantees. The weekly and manually started GitHub workflow keeps its table as an
artifact. `python3 -m unittest discover -s tools -p test_pairs.py` checks the tool without a compiler.

Each C file has a JSON file with the same stem. Functions named `name__way` are paired with every other way of `name`; a function without another way is compared at two optimization levels. `build`, `try`, and `run` accept one or more stems, or use all files when none are given. `try` uses the local C compiler with undefined-behavior sanitization, edge inputs, and one million reproducible random inputs. This is testing, not a proof. `run` builds Matchmark first unless `--command` supplies a different command.
