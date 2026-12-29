.text
.globl example
.type example, @function
example:
  slli a4,a1,2
  add a4,a0,a4
1:
  beq a4,a0,2f
  addi a4,a4,-4
  lw a5,0(a4)
  sub a2,a2,a5
  j 1b
2:
  mv a0,a2
  ret
