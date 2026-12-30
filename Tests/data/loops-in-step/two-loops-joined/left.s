.text
.globl example
.type example, @function
example:
  slli a1,a1,2
  add a4,a0,a1
  mv a5,a0
  li a2,0
  li a3,0
1:
  beq a5,a4,2f
  lw a6,0(a5)
  add a2,a2,a6
  addi a5,a5,4
  j 1b
2:
  beq a0,a4,3f
  lw a6,0(a0)
  xor a3,a3,a6
  addi a0,a0,4
  j 2b
3:
  mv a0,a2
  mv a1,a3
  ret
