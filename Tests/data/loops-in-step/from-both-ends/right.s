.text
.globl example
.type example, @function
example:
  li a2,0
  slli a1,a1,2
  add a3,a0,a1
1:
  beq a0,a3,2f
  addi a3,a3,-4
  lw a4,0(a0)
  lw a5,0(a3)
  add a2,a2,a4
  add a2,a2,a5
  addi a0,a0,4
  j 1b
2:
  mv a0,a2
  ret
