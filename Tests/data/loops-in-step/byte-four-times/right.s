.text
.globl example
.type example, @function
example:
  andi a1,a1,255
  slli a5,a1,8
  or a1,a1,a5
  slli a5,a1,16
  or a1,a1,a5
  add a2,a0,a2
1:
  beq a0,a2,2f
  sw a1,0(a0)
  addi a0,a0,4
  j 1b
2:
  ret
