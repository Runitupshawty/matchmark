.text
.globl example
.type example, @function
example:
  li a2,0
  add a4,a0,a1
1:
  beq a0,a4,2f
  lbu a5,0(a0)
  add a2,a2,a5
  addi a0,a0,1
  j 1b
2:
  mv a0,a2
  ret
