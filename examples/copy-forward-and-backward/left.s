.text
.globl example
.type example, @function
example:
  mv t0,a0
  mv t1,a1
  addi t2,a0,40
1:
  lw t3,0(t1)
  sw t3,0(t0)
  addi t0,t0,4
  addi t1,t1,4
  bne t0,t2,1b
  ret
