---
name: measure-compiler-pairs
description: Use when a search or judge change may settle more or fewer compiler pairs or change their time, or when adding a pair.
---

# Measure compiler pairs

Read [arithmetic benchmarks](../../../arithmetic/README.md) for the pairs and commands.
Measure changes in `Matchmark/Prove/`, judge execution or the pairs; documents, tests and tools alone do not need a benchmark.

## 1. Choose the measurement

| Question | Run |
|---|---|
| Did a change lose a pair or slow it down? | Compare old and new programs on selected pairs on the same machine. |
| How many pairs does a branch settle? | Run `gh workflow run benchmark.yml --ref BRANCH` and inspect its `arithmetic-results` artifact; allow about 20 minutes. It fails if a pair loses its recorded verdict. |

From a fork, run the workflow there, or say in the pull request that it was not run.

## 2. Compare versions

- Build the old commit and copy `.lake/build/bin/matchmark` to a distinct path.
- Build the new commit and copy its program to another path.
- Run both on the same pairs at the same time, or alternate old, new, old, new.
- Pass the executable and search options through `--command`; use fresh searches:

```sh
python3 tools/pairs.py run --only PAIR --jobs 1 --command '/path/to/matchmark compare --fresh --seconds 120' --output result.md
```

The runner starts the command in the current checkout. A program copied to another path works there: Matchmark writes and compiles its own lemmas for its version. The matching Lean toolchain and checker programs must be available.

## 3. Choose and interpret pairs

- Include small pairs, the slowest settled pairs in [results.md](../../../arithmetic/results.md), and pairs near the changed behavior.
- Measure the same program twice to estimate ordinary variation before calling a difference meaningful.
- A busy or slower machine can make a pair miss its time limit; compare under similar load.
- Lean startup, compiled lemmas and six checkers contribute fixed work even when search gets faster.
- Record the commits, general machine type, concurrency, settled count, median and slowest time.
- The target is at least 95 of 100 pairs of each kind within two minutes.
- Let the tool write `results.md` from a whole run; do not edit it by hand or replace it with a partial run.
  A run that misses a recorded verdict writes `results-new.md` instead.

## 4. Add a pair

- Add a function to one of the four C files: use `name__way` for several ways, or `name` for two optimisation levels.
- Run `python3 tools/pairs.py try` before `python3 tools/pairs.py build`.
- Inspect the generated JSON diff. Do not select pairs by Matchmark's answer.

## If a pair becomes unknown

Read the reason in the last column and follow [find-out-why-an-answer-is-unknown](../../../../Matchmark/Prove/.agents/skills/find-out-why-an-answer-is-unknown/SKILL.md).

## If a pair becomes different

Run the reported input on both sides. Investigate whether the C functions, compiler or Matchmark is wrong.

## If the compiler gives different words

Check the compiler version and flags, then inspect the generated JSON before accepting the change.

## If a run is cut off

The table is written only at the end; a stopped run does not produce a complete table.
