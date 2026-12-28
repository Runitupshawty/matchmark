# float-compare-nan

Two comparisons of floating-point numbers for processors without floating-point instructions: the functions `__lesf2`
and `__gesf2` of LLVM's runtime library. They return the same for all numbers. When one of the two inputs is not a
number (NaN), the left returns 1 and the right returns -1.

The two functions do the same except for this result, so both sides are compiled from one file. Its code is LLVM's,
under the Apache License 2.0 with LLVM exceptions. The head of [compare.c](compare.c) says what was changed in
the [original].

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32 -O2`, with `-DUNORDERED=1` for the left and `-DUNORDERED=-1` for the
right. The claim ignores the argument registers `a1` through `a7` and the temporary registers. See `expected.json` for
the independent evidence.

[original]: https://github.com/llvm/llvm-project/blob/c0d4a97f991185906495e98afd967911d9efbd83/compiler-rt/lib/builtins/fp_compare_impl.inc
