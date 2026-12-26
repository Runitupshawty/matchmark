.text
.globl example
.type example, @function
example:
  li t0,255
  bltu t0,a0,1f
  ret
1:
  mv a0,t0
  ret
