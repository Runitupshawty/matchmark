.text
.globl example
.type example, @function
example:
  xor t0,a0,a1
  and a0,a0,a1
  srli t0,t0,1
  add a0,a0,t0
  ret

