.text
.globl example
.type example, @function
example:
  li t0,0
  li t1,0
  li t2,10
1:
  slli t3,t0,2
  add t3,a0,t3
  lw t3,0(t3)
  add t1,t1,t3
  addi t0,t0,1
  bne t0,t2,1b
  mv a0,t1
  ret
