.text
.globl example
.type example, @function
example:
  addi a0,a0,-1
  srli t0,a0,1
  or a0,t0,a0
  srli t0,a0,2
  or a0,t0,a0
  srli t0,a0,4
  or a0,t0,a0
  srli t0,a0,8
  or a0,t0,a0
  srli t0,a0,16
  or a0,t0,a0
  addi a0,a0,1
  ret

