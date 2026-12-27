.text
.globl example
.type example, @function
example:
  li t0,32
  li t1,0xedb88320
  not a0,a0
1:
  andi t2,a0,1
  neg t2,t2
  and t2,t2,t1
  srli a0,a0,1
  xor a0,a0,t2
  addi t0,t0,-1
  bnez t0,1b
  not a0,a0
  ret
