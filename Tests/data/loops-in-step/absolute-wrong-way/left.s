.text
.globl example
.type example, @function
example:
  li a2,0
  li a3,0
1:
  bgeu a3,a1,3f
  slli a4,a3,2
  add a4,a0,a4
  lw a5,0(a4)
  bgez a5,2f
  neg a5,a5
2:
  add a2,a2,a5
  addi a3,a3,1
  j 1b
3:
  mv a0,a2
  ret
