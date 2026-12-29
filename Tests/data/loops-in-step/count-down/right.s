.text
.globl example
.type example, @function
example:
  li a2,0
  mv a3,a1
1:
  beqz a3,2f
  lw a5,0(a0)
  add a2,a2,a5
  addi a0,a0,4
  addi a3,a3,-1
  j 1b
2:
  mv a0,a2
  ret
