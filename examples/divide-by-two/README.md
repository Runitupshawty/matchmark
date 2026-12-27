# divide-by-two

Signed division by two agrees with a corrected arithmetic shift. Both programs were written for this example and are available under the project license.

The RV32IM assembly is built with GCC using `-march=rv32im -mabi=ilp32`. The claim compares all registers except `t0` through `t6`.
