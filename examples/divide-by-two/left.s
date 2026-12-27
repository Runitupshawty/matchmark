.text
.globl example
.type example, @function
example:
  li t0,2
  div a0,a0,t0
  ret
