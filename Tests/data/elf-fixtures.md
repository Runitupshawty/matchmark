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
