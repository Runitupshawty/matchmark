.text
.globl example
.type example, @function
example:
  beq a2,zero,.L1
  slli a2,a2,2
  add a2,a1,a2
.L3:
  lw a5,0(a1)
  addi a1,a1,4
  addi a0,a0,4
  sw a5,-4(a0)
  bne a1,a2,.L3
.L1:
  ret
