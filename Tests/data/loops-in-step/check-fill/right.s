.text
.globl example
.type example, @function
example:
  li a5,0
.L2:
  bne a5,a2,.L3
  ret
.L3:
  slli a4,a5,2
  add a4,a0,a4
  sw a1,0(a4)
  addi a5,a5,1
  j .L2
