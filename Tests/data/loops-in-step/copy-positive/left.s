.text
.globl example
.type example, @function
example:
  li a3,0
1:
  bgeu a3,a2,3f
  slli a4,a3,2
  add a5,a0,a4
  lw a6,0(a5)
  bgez a6,2f
  li a6,0
2:
  add a5,a1,a4
  sw a6,0(a5)
  addi a3,a3,1
  j 1b
3:
  ret
