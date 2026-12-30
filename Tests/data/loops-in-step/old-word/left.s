.text
.globl example
.type example, @function
example:
  slli a4,a1,2
  add a4,a0,a4
  li a5,0
1:
  beq a0,a4,2f
  lw a6,0(a0)
  add a6,a6,a2
  sw a6,0(a0)
  lw a7,0(a0)
  add a5,a5,a7
  addi a0,a0,4
  j 1b
2:
  mv a0,a5
  ret
