.text
.globl example
.type example, @function
example:
  beq a2,zero,.L1
  slli a2,a2,2
  add a2,a0,a2
.L3:
  sw a1,0(a0)
  addi a0,a0,4
  bne a0,a2,.L3
.L1:
  ret
