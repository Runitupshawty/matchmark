.text
.globl example
.type example, @function
example:
  li a3,0
  slli a2,a2,2
  add a4,a0,a2
1:
  beq a0,a4,2f
  lw a5,0(a0)
  lw a6,0(a1)
  add a3,a3,a5
  add a3,a3,a6
  addi a0,a0,4
  addi a1,a1,4
  j 1b
2:
  mv a0,a3
  ret
