.text
.globl example
.type example, @function
example:
  li a2,0
  li a6,0
  slli a4,a1,2
  add a4,a0,a4
1:
  beq a0,a4,2f
  lw a5,0(a0)
  lui a3,0x12345
  bne a5,a3,3f
  li a6,1
3:
  add a2,a2,a5
  addi a0,a0,4
  j 1b
2:
  add a0,a2,a6
  ret
