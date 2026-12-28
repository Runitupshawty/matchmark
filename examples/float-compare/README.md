# float-compare

The comparison of two floating-point numbers for processors without floating-point instructions, compiled at two
optimization levels. It is the function `__lesf2` of LLVM's runtime library, under the Apache License 2.0 with LLVM
exceptions. The head of [compare.c](compare.c) says what was changed in the [original].

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32 -DUNORDERED=1`, with `-O1` for the left and `-O2` for the right. The
claim ignores the argument registers `a1` through `a7` and the temporary registers. See `expected.json` for the
independent evidence.

[original]: https://github.com/llvm/llvm-project/blob/c0d4a97f991185906495e98afd967911d9efbd83/compiler-rt/lib/builtins/fp_compare_impl.inc
