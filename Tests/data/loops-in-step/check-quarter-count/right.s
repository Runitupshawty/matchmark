.text
.globl example
.type example, @function
example:
  srli a1,a1,2
  li a2,0
  beqz a1,2f
1:
  lw a3,0(a0)
  lw a4,4(a0)
  lw a5,8(a0)
  lw a6,12(a0)
  add a2,a2,a3
  add a4,a4,a5
  add a2,a2,a6
  add a2,a2,a4
  addi a0,a0,16
  addi a1,a1,-1
  bnez a1,1b
2:
  mv a0,a2
  ret
