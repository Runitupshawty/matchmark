.text
.globl example
.type example, @function
example:
  slli a1,a1,2
  add a4,a0,a1
  li a2,0
  li a3,0
1:
  beq a0,a4,2f
  lw a6,0(a0)
  add a2,a2,a6
  xor a3,a3,a6
  addi a0,a0,4
  j 1b
2:
  mv a0,a2
  mv a1,a3
  ret
