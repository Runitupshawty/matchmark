.text
.globl example
.type example, @function
.option norvc
example:
  li t0,0
1:
  andi t1,a0,1
  add t0,t0,t1
  srli a0,a0,1
  bnez a0,1b
  mv a0,t0
  ret
