.text
.globl example
.type example, @function
example:
  and t0,a0,a1
  xor a0,a0,a1
  srli a0,a0,1
  add a0,a0,t0
  ret

