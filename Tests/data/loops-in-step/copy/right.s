.text
.globl example
.type example, @function
example:
  slli a4,a2,2
  add a4,a0,a4
1:
  beq a0,a4,2f
  lw a6,0(a0)
  sw a6,0(a1)
  addi a0,a0,4
  addi a1,a1,4
  j 1b
2:
  ret
