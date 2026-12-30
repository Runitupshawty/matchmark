# multiply-optimization-levels

The same C function at two optimization levels. Both multiply `pieces` by `price`. For ten times `boxes`, the left side shifts and adds, and the right side has a second `mul`, which takes fewer instructions. Both versions were written for this example.

Compiled with GCC 16.2.0, `-march=rv32im -mabi=ilp32`, with `-O2` for the left and `-Os` for the right. The claim ignores argument and temporary register clobbers. See `expected.json` for the independent evidence.
