.text
.globl example
.type example, @function
example:
  li a5,0
  li a4,0
.L2:
  bne a5,a1,.L3
  mv a0,a4
  ret
.L3:
  slli a3,a5,2
  add a3,a0,a3
  lw a3,0(a3)
  addi a5,a5,1
  add a4,a4,a3
  j .L2
