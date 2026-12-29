.text
.globl example
.type example, @function
example:
  beq a2,zero,.L1
  mv a5,a1
  slli a2,a2,2
  add a1,a1,a2
.L3:
  lw a4,0(a5)
  sw a4,0(a0)
  addi a5,a5,4
  addi a0,a0,4
  bne a5,a1,.L3
.L1:
  ret
