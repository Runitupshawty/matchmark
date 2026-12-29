.text
.globl example
.type example, @function
example:
  slli a4,a2,2
  add a4,a0,a4
1:
  beq a0,a4,4f
  lw a6,0(a0)
  bltz a6,2f
  sw a6,0(a1)
  j 3f
2:
  sw zero,0(a1)
3:
  addi a0,a0,4
  addi a1,a1,4
  j 1b
4:
  ret
