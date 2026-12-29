# Moved variables

## Questions that the definitions answer

Each question is a small piece of C with the machine code of one side. The linker puts `x` at `0x9000` on the left
and at `0xa000` on the right, and `y` the other way round.

| Question | C | Left side |
|---|---|---|
| The address of a variable in a register at the end | `return &x;` | `lui a0, 0x9; ret` |
| The address stored to memory | `p = &x;` | `lui a5, 0x9; sw a5, %lo(p)(…)` |
| The address compared with zero | `return &x != 0;` | `lui a0, 0x9; snez a0, a0` |
| The address compared with another one | `return q == &x;` | `lui a5, 0x9; sub a0, a0, a5; seqz a0, a0` |
| Two addresses subtracted | `return (char *)&y - (char *)&x;` | `li a0, 0x1000` |
| An address one byte behind the end | `return &x + 1;` and `return *(&x + 1);` | `lui a0, 0x9; addi a0, a0, 4` |
| An address through a shift | `return (uintptr_t)&x >> 4;` | `li a0, 0x900` |
| A pointer that was in memory at the start | `return *p;`, where `p` points to `x` | `lw a5, %lo(p)(…); lw a0, 0(a5)` |
| A variable of another size on one side | `char buf[16];` and `char buf[32];` | `lui a5, 0x9; lbu a0, 20(a5)` |
| A variable on one side only | `static int cache;` in one build | `lui a5, 0x9; lw a0, 0(a5)` |
| Two variables that changed places | `x = y;` | `lui a5, 0xa; lw a4, 0(a5); lui a5, 0x9; sw a4, 0(a5)` |
| A variable that overlaps a buffer of the caller | `void f(int *q) { *q = 1; x = 2; }`, called as `f(&x)` | `sw t0, 0(a0); lui a5, 0x9; sw t1, 0(a5)` |
| Constant data in both programs | `return digits[i];` with `const char digits[] = "0123456789";` | `lui a5, 0x9; add a5, a5, a0; lbu a0, 0(a5)` |
| A variable found through `gp` | `return x;` | `lw a0, -2000(gp)` |
| The address of a function | `register(handler);` | `lui a0, 0x9; addi a0, a0, 0x120; call register` |
