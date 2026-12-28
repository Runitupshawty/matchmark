.text
.globl example
.type example, @function
example:
  li t0,1
  li t1,2
  sw t1,0(a1)
  sw t0,0(a0)
  ret
