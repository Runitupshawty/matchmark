.text
.globl example
.type example, @function
example:
  li t1,0xedb88320
  not a0,a0
.rept 32
  andi t2,a0,1
  neg t2,t2
  and t2,t2,t1
  srli a0,a0,1
  xor a0,a0,t2
.endr
  not a0,a0
  ret
