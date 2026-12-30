.text
.globl example
.type example, @function
example:
  slli a4,a2,2
  add a4,a0,a4
1:
  beq a0,a4,2f
  lw a5,0(a0)
  lw a6,4(a0)
  sw a5,0(a1)
  sw a6,4(a1)
  addi a0,a0,8
  addi a1,a1,8
  j 1b
2:
  ret
