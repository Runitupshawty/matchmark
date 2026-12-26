.text
.globl example
.type example, @function
example:
  li t0,255
  bgeu t0,a0,1f
  mv a0,t0
1:
  ret
