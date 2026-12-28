.text
.globl example
.type example, @function
example:
  addi t0,a0,40
  li t1,0
1:
  lw t2,0(a0)
  addi a0,a0,4
  add t1,t1,t2
  bne a0,t0,1b
  mv a0,t1
  ret
