.text
.globl example
.type example, @function
example:
  mv t0,a0
  addi t1,a0,40
1:
  sw zero,0(t0)
  addi t0,t0,4
  bne t0,t1,1b
  ret
