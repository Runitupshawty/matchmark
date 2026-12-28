.text
.globl example
.type example, @function
example:
  addi t0,a0,40
  li t1,0
1:
  addi t0,t0,-4
  lw t2,0(t0)
  add t1,t1,t2
  bne t0,a0,1b
  mv a0,t1
  ret
