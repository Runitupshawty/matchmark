.text
.globl example
.type example, @function
example:
  andi t0,a0,255
  slli t0,t0,24
  srli t1,a0,8
  andi t1,t1,255
  slli t1,t1,16
  or t0,t0,t1
  srli t1,a0,16
  andi t1,t1,255
  slli t1,t1,8
  or t0,t0,t1
  srli a0,a0,24
  or a0,a0,t0
  ret

