.text
.globl example
.type example, @function
example:
  slt t0,a0,zero
  slt t1,zero,a0
  sub a0,t1,t0
  ret

