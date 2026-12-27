.text
.globl example
.type example, @function
example:
  li t0,32
  li t1,0
1:
  andi t2,a0,1
  add t1,t1,t2
  srli a0,a0,1
  addi t0,t0,-1
  bnez t0,1b
  mv a0,t1
  ret
