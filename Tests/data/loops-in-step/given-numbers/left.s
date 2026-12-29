.text
.globl example
.type example, @function
example:
  li t0,0
  li t1,0
1:
  bgeu t1,a1,2f
  slli t2,t1,2
  add t2,a0,t2
  lw t3,0(t2)
  lw t4,0(a2)
  add t3,t3,t4
  add t0,t0,t3
  addi t1,t1,1
  j 1b
2:
  mv a0,t0
  ret
