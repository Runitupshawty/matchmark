.text
.globl example
.type example, @function
example:
  addi t0,zero,1
  slli t0,t0,31
  xor t0,a0,t0
  sltiu t0,t0,1
  srai t1,a0,31
  xor a0,a0,t1
  sub a0,a0,t1
  add a0,a0,t0
  ret

