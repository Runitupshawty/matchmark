.text
.globl example
.type example, @function
example:
  li a2,0
1:
  beqz a1,2f
  lw a3,0(a0)
  lw a4,4(a0)
  lw a5,8(a0)
  lw a6,12(a0)
  add a3,a3,a4
  add a5,a5,a6
  add a2,a2,a3
  add a2,a2,a5
  addi a0,a0,16
  addi a1,a1,-4
  j 1b
2:
  mv a0,a2
  ret
