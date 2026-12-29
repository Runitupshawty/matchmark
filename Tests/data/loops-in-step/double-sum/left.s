.text
.globl example
.type example, @function
example:
  li a2,0
  li a3,0
1:
  bgeu a3,a1,2f
  slli a4,a3,2
  add a4,a0,a4
  lw a5,0(a4)
  slli a5,a5,1
  add a2,a2,a5
  addi a3,a3,1
  j 1b
2:
  mv a0,a2
  ret
