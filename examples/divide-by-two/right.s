.text
.globl example
.type example, @function
example:
  srli t0,a0,31
  add a0,a0,t0
  srai a0,a0,1
  ret
