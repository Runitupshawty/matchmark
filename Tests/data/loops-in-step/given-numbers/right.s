.text
.globl example
.type example, @function
example:
  li a7,0
  slli a6,a1,2
  add a6,a0,a6
1:
  beq a0,a6,2f
  lw a5,0(a0)
  lw a4,0(a2)
  add a7,a7,a4
  add a7,a7,a5
  addi a0,a0,4
  j 1b
2:
  mv a0,a7
  ret
