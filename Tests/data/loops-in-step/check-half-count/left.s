.text
.globl example
.type example, @function
example:
  beq a1,zero,.L4
  slli a1,a1,2
  mv a5,a0
  add a1,a0,a1
  li a0,0
.L3:
  lw a4,0(a5)
  addi a5,a5,4
  add a0,a0,a4
  bne a5,a1,.L3
  ret
.L4:
  li a0,0
  ret
