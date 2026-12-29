.text
.globl example
.type example, @function
example:
  li a2,0
  slli a4,a1,2
  add a4,a0,a4
1:
  beq a0,a4,4f
  lw a5,0(a0)
  addi a0,a0,4
  bltz a5,2f
  add a2,a2,a5
  j 3f
2:
  sub a2,a2,a5
3:
  j 1b
4:
  mv a0,a2
  ret
