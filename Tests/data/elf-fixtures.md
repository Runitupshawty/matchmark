# ELF test files

`elf-c-assembly.o` is compiled from `examples/c-versus-assembly/left.c` with
`riscv64-elf-gcc -march=rv32i -mabi=ilp32 -O1 -c`.

The files `elf-left.o` and `elf-right.o` are compiled from the C example in
`examples/c-optimization-levels/left.c` and `right.c`, respectively, with
`riscv64-elf-gcc -march=rv32i -mabi=ilp32 -O1 -c` and `-O2 -c`. The linked
file is made from `elf-left.o` with `riscv64-elf-gcc -march=rv32i -mabi=ilp32
-nostdlib -Wl,-e,example`. The test's expected words come from
`riscv64-elf-objdump -d`.

`elf-reloc.o` is compiled with `-march=rv32i -mabi=ilp32 -O1 -c` from:

```c
extern int other(int);
int calls_other(int x) { return other(x) + 1; }
```

`elf-edge.o` is assembled with `-march=rv32i -mabi=ilp32 -c` from:

```asm
.text
.type unsized,@function
.global unsized
unsized:
  ret
.type duplicate,@function
duplicate:
  ret
.size duplicate, .-duplicate
```

`elf-duplicate.o` links `elf-edge.o` with a second object containing the same
local `duplicate` function, using `riscv64-elf-ld -m elf32lriscv -r`.

`elf-reloc-adjacent.o` and `elf-reloc-overlap.o` have two adjacent one-word functions.
A relocation at the first function is respectively `R_RISCV_JAL` (four bytes) or
`R_RISCV_CALL` (eight bytes), exercising the boundary of the second function.

`elf-compressed.o` is compiled from `examples/c-optimization-levels/left.c` with
`riscv64-elf-gcc -march=rv32ic -mabi=ilp32 -O1 -c`.

`elf-compressed-edge.o` is assembled with `-march=rv32ic -mabi=ilp32 -c` from:

```asm
.text
.option rvc
.short 0x0001
.globl even
.type even,@function
even:
.short 0x8082
.size even,.-even
.globl incomplete
.type incomplete,@function
incomplete:
.short 0x0093
.size incomplete,.-incomplete
.globl odd
.type odd,@function
.set odd, .+1
.size odd, 2
.short 0x0001
.globl before
.type before,@function
before:
.short 0xa001
.reloc before, R_RISCV_RVC_JUMP, missing
.size before,.-before
.globl after
.type after,@function
after:
.short 0x8082
.size after,.-after
```

`elf-m.o` and `elf-mac.o` are compiled from `examples/c-optimization-levels/left.c` with
`riscv64-elf-gcc -mabi=ilp32 -O1 -c`, using `-march=rv32im` and `-march=rv32imac` respectively.

`elf-builds-old.elf` and `elf-builds-new.elf` use the following sources, linked with
`riscv64-elf-gcc -march=rv32i -mabi=ilp32 -mno-relax -nostdlib -Wl,-e,same`, and
`-Wa,--defsym,NEW=0` or `-Wa,--defsym,NEW=1` respectively:

```asm
.text
.globl same
.type same,@function
same:
  addi a0,a0,1
  addi a0,a0,2
  ret
.size same,.-same
.globl changed
.type changed,@function
changed:
.if NEW
  addi a0,a0,2
.else
  addi a0,a0,1
.endif
  ret
.size changed,.-changed
.globl address
.type address,@function
address:
  auipc a0,0
  ret
.size address,.-address
.globl calls
.type calls,@function
calls:
  jal ra,same
  ret
.size calls,.-calls
.globl leaves
.type leaves,@function
leaves:
  j same
.size leaves,.-leaves
.globl runs_on
.type runs_on,@function
runs_on:
  addi a0,a0,1
.size runs_on,.-runs_on
.globl unsized
.type unsized,@function
unsized:
  ret
.type twice,@function
twice:
  ret
.size twice,.-twice
.if NEW
.globl only_new
.type only_new,@function
only_new:
  ret
.size only_new,.-only_new
.else
.globl only_old
.type only_old,@function
only_old:
  ret
.size only_old,.-only_old
.endif

.section .rodata
.globl table
.type table,@object
table:
.if NEW
.word 2
.else
.word 1
.endif
.size table,.-table

# Second source
.text
.type twice,@function
twice:
  ret
.size twice,.-twice
```

`elf-table.elf` is linked with `riscv64-elf-gcc -march=rv32i -mabi=ilp32 -mno-relax -nostdlib`
and `-Wl,-e,add_table` from:

```asm
.text
.globl add_table
.type add_table,@function
add_table:
  lui a0,%hi(table)
  lw a1,%lo(table)(a0)
  lw a0,%lo(table+4)(a0)
  add a0,a0,a1
  ret
.size add_table,.-add_table
.section .rodata
.globl table
.type table,@object
table:
.word 1,2
.size table,.-table
.data
.globl value
.type value,@object
value:
.word 3
.size value,.-value
.bss
.globl buffer
.type buffer,@object
buffer:
.zero 4
.size buffer,.-buffer
```

`elf-data-reloc.o` is assembled with `riscv64-elf-gcc -march=rv32i -mabi=ilp32 -mno-relax -c` from:

```asm
.text
.globl example
.type example,@function
example:
  ret
.size example,.-example
.data
.globl pointer
.type pointer,@object
pointer:
.word example
.size pointer,.-pointer
```

`elf-claims-old.elf` and `elf-claims-new.elf` are linked with
`riscv64-elf-gcc -march=rv32i -mabi=ilp32 -nostdlib -Wl,-e,main` from these sources:

```asm
.text
.globl main, clear, sum, parse
.type main,@function
main: li a0,0; ret
.size main,.-main
.type clear,@function
clear: addi a0,a0,1; ret
.size clear,.-clear
.type sum,@function
sum: addi a0,a0,1; ret
.size sum,.-sum
.type parse,@function
parse: lw a0,0(a0); ret
.size parse,.-parse
```

The new file uses:

```asm
.text
.globl main, clear, sum, parse, extra
.type main,@function
main: li a0,0; ret
.size main,.-main
.type clear,@function
clear: addi a0,a0,1; addi a0,a0,0; ret
.size clear,.-clear
.type sum,@function
sum: addi a0,a0,2; ret
.size sum,.-sum
.type parse,@function
parse: lw a0,0(a0); addi a0,a0,1; ret
.size parse,.-parse
.type extra,@function
extra: ret
.size extra,.-extra
```

`elf-frames-old.elf` and `elf-frames-new.elf` are linked with
`riscv64-elf-gcc -march=rv32i -mabi=ilp32 -mno-relax -nostdlib -Wl,-e,main`, each from an assembly source and an object
file. The object files are compiled with `riscv64-elf-gcc -march=rv32i -mabi=ilp32 -fno-omit-frame-pointer -c`, with
`-O2` for the old one and `-Os` for the new one, from:

```c
int blank(int c) { return c == ' ' || c == '\t'; }
```

The old assembly source is:

```asm
.text
.globl main
.type main,@function
main: li a0,0; ret
.size main,.-main
.globl above
.type above,@function
above: addi sp,sp,-16; sw a0,16(sp); addi sp,sp,16; ret
.size above,.-above
.globl sizes
.type sizes,@function
sizes: addi sp,sp,-16; sw a0,0(sp); lw a0,0(sp); addi sp,sp,16; ret
.size sizes,.-sizes
.globl twice
.type twice,@function
twice: addi sp,sp,-16; sw a0,12(sp); addi sp,sp,-32; sw a0,0(sp); lw a0,0(sp); addi sp,sp,32; lw a0,12(sp); addi sp,sp,16; ret
.size twice,.-twice
.globl plain
.type plain,@function
plain: slli a0,a0,1; ret
.size plain,.-plain
.globl byregister
.type byregister,@function
byregister: li t0,-16; add sp,sp,t0; sw a0,0(sp); lw a0,0(sp); sub sp,sp,t0; ret
.size byregister,.-byregister
.globl unrestored
.type unrestored,@function
unrestored: addi sp,sp,-16; ret
.size unrestored,.-unrestored
```

The new one is:

```asm
.text
.globl main
.type main,@function
main: li a0,0; ret
.size main,.-main
.globl above
.type above,@function
above: addi sp,sp,-16; addi sp,sp,16; ret
.size above,.-above
.globl sizes
.type sizes,@function
sizes: addi sp,sp,-32; sw a0,0(sp); lw a0,0(sp); addi sp,sp,32; ret
.size sizes,.-sizes
.globl twice
.type twice,@function
twice: ret
.size twice,.-twice
.globl plain
.type plain,@function
plain: add a0,a0,a0; ret
.size plain,.-plain
.globl byregister
.type byregister,@function
byregister: addi sp,sp,-16; addi sp,sp,16; ret
.size byregister,.-byregister
.globl unrestored
.type unrestored,@function
unrestored: ret
.size unrestored,.-unrestored
```

`elf-calls-old.elf` and `elf-calls-new.elf` have functions that call others. They are made with

```sh
F="-march=rv32i -mabi=ilp32 -ffreestanding -fno-asynchronous-unwind-tables"
riscv64-elf-gcc $F -O2 -c functions.c -o functions.o
riscv64-elf-gcc $F -O2 -c callers.c -o old.o; riscv64-elf-gcc $F -Os -DNEW -c callers.c -o new.o
for n in 0 1; do riscv64-elf-gcc $F -Wa,--defsym,NEW=$n -c more.s -o more$n.o; done
riscv64-elf-ld -m elf32lriscv -Ttext=0x1000 -e main --defsym=ext=0x5000 old.o more0.o functions.o -o elf-calls-old.elf
riscv64-elf-ld -m elf32lriscv -Ttext=0x2000 -e main --defsym=ext=0x6000 new.o more1.o functions.o -o elf-calls-new.elf
```

`ext` is an address without a function. `functions.c` has the functions that are called, the same in both programs:

```c
#include <stdarg.h>
#define N __attribute__((noipa))
N int g(int x) { volatile int y = x; return y + 1; }
N int seven(void) { return 7; }
N int nine(int a, int b, int c, int d, int e, int f, int g, int h, int i) {
  return a - b + c - d + e - f + g - h + i; }
N int same(int x) { return x; }
N void put(int *p, int v) { *p = v; }
N int count(int n) { return n ? count(n - 1) + seven() : 0; }
N int sum(int n, ...) {
  va_list a; va_start(a, n); int s = 0; while (n--) s += va_arg(a, int); return s; }
```

`callers.c`:

```c
#define N __attribute__((noipa))
extern int g(int), seven(void), same(int), ext(int, int), count(int), sum(int, ...);
extern int nine(int, int, int, int, int, int, int, int, int);
extern void put(int *, int);
#ifdef NEW
N static int part(int x) { return g(x) + 2; }
int helped(int x) { return part(x) + 1; }
int twice(int x) { return g(x) * 2; }
#else
N static int inner(int x) { return seven() + x; }
N static int outer(int x) { return g(inner(x)); }
int helped(int x) { return outer(x) + 3; }
int twice(int x) { int y = g(x); return y + y; }
#endif
int no_arguments(void) { return seven() + seven(); }
int nine_arguments(int x) { return nine(x, 2, 3, 4, 5, 6, 7, 8, 9) + x; }
int no_code(int x) { return ext(x, x + 1) + 1; }
int nobody_reads(int x) { g(x); return x; }
int through(int x) { return same(g(x)); }
int local(int x) { int v; put(&v, x); return v; }
int recursive(int x) { return count(x) - 1; }
int variable(int x) { return sum(2, x, 5); }
int main(void) { return 0; }
```

`more.s`:

```asm
.macro function name
.globl \name
.type \name,@function
\name:
.endm
.macro end name
.size \name,.-\name
.endm
.text
function tail
.if NEW
  addi a0,a0,1
  addi a0,a0,2
.else
  addi a0,a0,3
.endif
  j g
end tail
function kept
  addi sp,sp,-16
  sw ra,12(sp)
  call g
  lw ra,12(sp)
  addi sp,sp,16
  ret
end kept
.if NEW
.zero 16
.endif
function other_call
  addi sp,sp,-16
  sw ra,12(sp)
.if NEW
  call same
.else
  call g
.endif
  lw ra,12(sp)
  addi sp,sp,16
  ret
end other_call
function outside_call
  j ext
end outside_call
function nowhere
.if NEW
  nop
.endif
  addi sp,sp,-16
  sw ra,12(sp)
  jal ra,g+4
  lw ra,12(sp)
  addi sp,sp,16
  ret
end nowhere
function rare
  addi sp,sp,-16
  sw ra,12(sp)
.if NEW
  beqz a0,rare.cold
.else
  bnez a0,1f
  j rare.cold
1:
.endif
rare_back:
  lw ra,12(sp)
  addi sp,sp,16
  ret
end rare
function pair
.if NEW
  add a0,a0,a1
.else
  addi a0,a0,1
.endif
  ret
end pair
function uneven
  addi sp,sp,-16*(NEW+1)
  sw ra,12(sp)
  call pair
  lw ra,12(sp)
  addi sp,sp,16*(NEW+1)
  ret
end uneven
.section .text.unlikely,"ax",@progbits
.type rare.cold,@function
rare.cold:
  sw a1,8(sp)
  mv a0,a1
  call g
  j rare_back
.size rare.cold,.-rare.cold
```

`elf-never-old.elf` and `elf-never-new.elf` have functions that never return, and functions that call them. They are
linked with `riscv64-elf-gcc -march=rv32i -mabi=ilp32 -mno-relax -nostdlib -Wl,-e,stop`, and `-Wa,--defsym,NEW=0` or
`-Wa,--defsym,NEW=1` respectively, from:

```asm
.macro function name
.globl \name
.type \name,@function
\name:
.endm
.macro finish name
.size \name,.-\name
.endm
.text
# never returns: a loop
function stop
.if NEW
  nop
.endif
1: j 1b
finish stop
# never returns, and its last instruction is a call that shows it
function halt
  addi a0,a0,1
  jal stop
finish halt
# each calls the other one, and neither returns
function ping
  addi a0,a0,1
  jal pong
finish ping
function pong
  jal ping
finish pong
# returns on one path only
function maybe
  beqz a0,1f
  ret
1: jal stop
finish maybe
# returns in the new file only
function changes
.if NEW
  ret
.else
  j changes
.endif
finish changes
# never returns: the model covers none of these instructions, but a run can only go on behind them
function passes
  .word 0x30047073 # csrci mstatus,8
  .word 0x00c5a52f # amoadd.w a0,a2,(a1)
  ecall
  jalr a2
1: .word 0x10500073 # wfi
  j 1b
finish passes
# it is not known where the jump leads
function away
  beqz a0,1f
  jr a1
1: j 1b
finish away
# the last instruction is a call that can come back
function ends_maybe
  addi a0,a0,2
  jal maybe
finish ends_maybe
function ends_changes
  addi a0,a0,2
  jal changes
finish ends_changes
# calls TARGET with another sp than at the place behind the call, and that place returns a0
.macro caller name target
function \name
  beqz a0,1f
.if NEW
  addi a0,a1,1
  addi sp,sp,-16
.else
  addi sp,sp,-16
  addi a0,a1,1
.endif
  jal \target
1: ret
finish \name
.endm
caller calls_stop stop
caller calls_halt halt
caller calls_ping ping
caller calls_maybe maybe
caller calls_changes changes
caller calls_passes passes
caller calls_away away
# only the old file has this function, so its code is in the claim
.if NEW
caller calls_inner stop
.else
function inner
  jal stop
finish inner
caller calls_inner inner
.endif
```

`elf-rules-old.elf` and `elf-rules-new.elf` are linked with
`riscv64-elf-gcc -march=rv32i -mabi=ilp32 -mno-relax -nostdlib -Wl,-e,main` from these sources. `kept`, `wrong` and
`swapped` keep two registers in a stack frame and store a byte through `a0`; `leaf` has no frame. In the new file
`wrong` stores another number, and `swapped` keeps the registers in each other's places. The old source is:

```asm
.text
.globl main
.type main,@function
main: li a0,0; ret
.size main,.-main
.globl kept
.type kept,@function
kept: addi sp,sp,-16; sw s0,12(sp); sw s1,8(sp); mv s0,a0; addi s1,a1,1; sb s1,0(s0); lw s1,8(sp); lw s0,12(sp); addi sp,sp,16; ret
.size kept,.-kept
.globl wrong
.type wrong,@function
wrong: addi sp,sp,-16; sw s0,12(sp); sw s1,8(sp); mv s0,a0; addi s1,a1,1; sb s1,0(s0); lw s1,8(sp); lw s0,12(sp); addi sp,sp,16; ret
.size wrong,.-wrong
.globl swapped
.type swapped,@function
swapped: addi sp,sp,-16; sw s0,12(sp); sw s1,8(sp); mv s0,a0; addi s1,a1,1; sb s1,0(s0); lw s1,8(sp); lw s0,12(sp); addi sp,sp,16; ret
.size swapped,.-swapped
.globl leaf
.type leaf,@function
leaf: addi a1,a1,1; sb a1,0(a0); ret
.size leaf,.-leaf
```

The new one is:

```asm
.text
.globl main
.type main,@function
main: li a0,0; ret
.size main,.-main
.globl kept
.type kept,@function
kept: addi sp,sp,-16; sw s0,12(sp); sw s1,8(sp); addi s1,a1,1; mv s0,a0; sb s1,0(s0); lw s1,8(sp); lw s0,12(sp); addi sp,sp,16; ret
.size kept,.-kept
.globl wrong
.type wrong,@function
wrong: addi sp,sp,-16; sw s0,12(sp); sw s1,8(sp); mv s0,a0; addi s1,a1,2; sb s1,0(s0); lw s1,8(sp); lw s0,12(sp); addi sp,sp,16; ret
.size wrong,.-wrong
.globl swapped
.type swapped,@function
swapped: addi sp,sp,-16; sw s0,8(sp); sw s1,12(sp); mv s0,a0; addi s1,a1,1; sb s1,0(s0); lw s1,12(sp); lw s0,8(sp); addi sp,sp,16; ret
.size swapped,.-swapped
.globl leaf
.type leaf,@function
leaf: addi a2,a1,1; sb a2,0(a0); mv a1,a2; ret
.size leaf,.-leaf
```
