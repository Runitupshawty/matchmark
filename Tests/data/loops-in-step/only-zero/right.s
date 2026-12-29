.text
.globl example
.type example, @function
example:
  li a2,0
  li a3,0
1:
  slli a4,a3,2
  add a4,a0,a4
  lw a5,0(a4)
  add a2,a2,a5
  addi a3,a3,1
  bltu a3,a1,1b
  mv a0,a2
  ret
