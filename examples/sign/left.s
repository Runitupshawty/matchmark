.text
.globl example
.type example, @function
example:
  srai t0,a0,31
  sltu a0,zero,a0
  or a0,a0,t0
  ret

