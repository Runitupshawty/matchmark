.text
.globl example
.type example, @function
example:
  li a3,0
  slli a2,a2,2
  add a4,a0,a2
  add a5,a1,a2
1:
  beq a0,a4,2f
  lw a6,0(a0)
  add a3,a3,a6
  addi a0,a0,4
  j 1b
2:
  beq a1,a5,3f
  lw a6,0(a1)
  add a3,a3,a6
  addi a1,a1,4
  j 2b
3:
  mv a0,a3
  ret
