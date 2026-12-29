.text
.globl example
.type example, @function
example:
  li a2,0
1:
  beqz a1,2f
  addi a1,a1,-1
  slli a4,a1,2
  add a4,a0,a4
  lw a5,0(a4)
  add a2,a2,a5
  j 1b
2:
  mv a0,a2
  ret
