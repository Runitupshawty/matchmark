.text
.globl example
.type example, @function
example:
  lw t0,0(a1)
  sw t0,0(a0)
  lw t0,4(a1)
  sw t0,4(a0)
  lw t0,8(a1)
  sw t0,8(a0)
  lw t0,12(a1)
  sw t0,12(a0)
  ret
