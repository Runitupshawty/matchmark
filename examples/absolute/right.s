.text
.globl example
.type example, @function
example:
  srai t0,a0,31
  add a0,a0,t0
  xor a0,a0,t0
  ret

