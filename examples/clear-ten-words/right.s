.text
.globl example
.type example, @function
example:
  addi t0,a0,40
1:
  addi t0,t0,-4
  sw zero,0(t0)
  bne t0,a0,1b
  ret
