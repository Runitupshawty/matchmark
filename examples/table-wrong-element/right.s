.text
.globl example
.type example, @function
example:
  addi a1,a1,1
  andi a1,a1,15
  slli a1,a1,2
  add a0,a0,a1
  lw a0,0(a0)
  ret
