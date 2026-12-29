.text
.globl example
.type example, @function
example:
  li a2,0
  li a7,4
1:
  bltu a1,a7,2f
  lw a3,0(a0)
  lw a4,4(a0)
  lw a5,8(a0)
  lw a6,12(a0)
  add a2,a2,a3
  add a2,a2,a4
  add a2,a2,a5
  add a2,a2,a6
  addi a0,a0,16
  addi a1,a1,-4
  j 1b
2:
  beqz a1,3f
  lw a3,0(a0)
  add a2,a2,a3
  addi a0,a0,4
  addi a1,a1,-1
  j 2b
3:
  mv a0,a2
  ret
