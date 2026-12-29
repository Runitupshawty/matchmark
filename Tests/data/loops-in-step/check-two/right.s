.text
.globl example
.type example, @function
example:
  beqz a1,2f
  slli a4,a1,2
  add a4,a0,a4
  li a2,0
1:
  lw a5,0(a0)
  lw a3,4(a0)
  addi a0,a0,8
  add a2,a2,a5
  add a2,a2,a3
  bne a0,a4,1b
  mv a0,a2
  ret
2:
  li a0,0
  ret
