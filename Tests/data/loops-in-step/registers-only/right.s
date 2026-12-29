.text
.globl example
.type example, @function
example:
  li a7,0
  li a6,0
1:
  beq a6,a1,2f
  add a7,a7,a6
  addi a6,a6,1
  j 1b
2:
  mv a0,a7
  ret
