.text
.globl example
.type example, @function
example:
  lw t0,0(a1)
  lw t1,4(a1)
  lw t2,8(a1)
  lw t3,12(a1)
  sw t0,0(a0)
  sw t1,4(a0)
  sw t2,8(a0)
  sw t3,12(a0)
  ret
