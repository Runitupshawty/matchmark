.text
.globl example
.type example, @function
example:
  srli a1,a1,1
  li a2,0
1:
  beqz a1,2f
  lw a3,0(a0)
  lw a4,4(a0)
  add a2,a2,a3
  add a2,a2,a4
  addi a0,a0,8
  addi a1,a1,-1
  j 1b
2:
  mv a0,a2
  ret
