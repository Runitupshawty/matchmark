.text
.globl example
.type example, @function
example:
  slli a1,a1,2
  andi a1,a1,60
  add a0,a1,a0
  lw a0,0(a0)
  ret
