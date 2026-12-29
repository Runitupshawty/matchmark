.text
.globl example
.type example, @function
example:
  li a2,0
  li a3,0
  j 2f
1:
  lw a5,0(a0)
  add a2,a2,a5
  addi a0,a0,4
  addi a3,a3,1
2:
  bltu a3,a1,1b
  mv a0,a2
  ret
