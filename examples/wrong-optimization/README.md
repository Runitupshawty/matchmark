# wrong-optimization

A function before and after an optimization that changes its result. For `x` = 2, `low` = 0 and `high` = 1 the left code
returns 1 and the right code returns 2.

LLVM's optimizer turned the left function into the right one
([issue 53252](https://github.com/llvm/llvm-project/issues/53252)); LLVM 15 has the fix. The bug was found with
[Alive2](https://github.com/AliveToolkit/alive2), which compares programs in LLVM's own language. Both functions were
written in C for this example, after the LLVM code in the issue.

Compiled with GCC 16.2.0, `-march=rv32i -mabi=ilp32 -O2`. The claim ignores the argument registers `a1` through `a7` and
the temporary registers. See `expected.json` for the independent evidence.
