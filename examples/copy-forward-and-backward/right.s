.text
.globl example
.type example, @function
example:
  li t0,40
1:
  addi t0,t0,-4
  add t1,a1,t0
  lw t2,0(t1)
  add t1,a0,t0
  sw t2,0(t1)
  bnez t0,1b
  ret
