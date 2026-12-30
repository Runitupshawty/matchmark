.text
.globl example
.type example, @function
example:
  li a2,0
1:
  beqz a1,2f
  lw a3,0(a0)
  add a2,a2,a3
  addi a0,a0,4
  addi a1,a1,-1
  j 1b
2:
  mv a0,a2
  ret
