.text
.globl example
.type example, @function
example:
  slli a4,a1,2
  add a4,a0,a4
1:
  beq a0,a4,2f
  sw zero,0(a0)
  addi a0,a0,4
  j 1b
2:
  ret
