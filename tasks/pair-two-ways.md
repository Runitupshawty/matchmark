---
title: Let the pair tool compare two ways to write a function
milestone: 2
order: 42
status: open
needs: compiler-pairs
size: medium
touches: tools/pairs.py, tools/test_pairs.py, benchmarks/arithmetic
check: tools/check.sh
---

## Goal

The [compiler pairs](../benchmarks/arithmetic/README.md) compare each function with itself at two
optimization levels. The compiler then nearly always gives the same instructions, only in another order
or with other registers. Two ways to write a function give pairs that really differ. Teach
`tools/pairs.py` to make them, and start with five functions.

## Done when

- Each C file in `benchmarks/arithmetic/` has its pairs beside it, in a JSON file with the same name.
  `functions.c` and `pairs.json` become `easy.c` and `easy.json`. `build`, `try` and `run` take such
  names, as in `tools/pairs.py run choose`, and do all files if there is none.
- `min__compare` and `min__mask` are two ways to write the function `min`: two underscores separate the
  names. Every two ways of a function make a pair. A function with only one way is compared with itself
  at two levels, as today.
- The two sides of a pair from two ways differ in more than the order and the registers. The tool looks
  for such a pair at `-O2` first and then at the other levels. If there is none, it stops with the names
  of the two ways.
- Code may have branches and jumps that stay within the function, and more than one return. A call, or
  an address that a linker would have to fill in, is still an error.
- `tools/pairs.py try` compiles the C files with the ordinary compiler of the computer, `cc`, and gives
  all ways of a function the same inputs: numbers from the edges, such as 0, 1 and the largest and the
  smallest signed number, in all combinations, and a million random ones that are the same each time. If
  two ways differ, it names them and the input and fails. `tools/test_pairs.py` does this too where there
  is a `cc`.
- `run` builds Matchmark first, unless `--command` names another command. The table counts pairs without
  a branch and pairs with one separately.
- `choose.c` has five functions in two ways each, with their pairs in `choose.json`.

## Notes

The compiler option `-mno-relax` makes the assembler fill in the branches within a function. Then only
calls and addresses of data are left as relocations, and no linker is needed.

What "more than the order and the registers" means: set the bits of the registers in each instruction
word to zero, and see whether both sides have the same words equally often. The lowest seven bits of a
word tell where its registers are. For branches and jumps leave out the distance too. This needs no
compiler, so `tools/test_pairs.py` can check it for the JSON files.

`cc -fsanitize=undefined -fno-sanitize-recover` also stops at C code without a defined meaning, such as a
shift by 32.

`origin/attempt/varied-compiler-pairs-1` has five functions in two ways to start from. Its table is
wrong: it was made with an older build of Matchmark that was still in the folder. That is why `run`
has to build first.
