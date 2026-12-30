.text
.globl example
.type example, @function
example:
  beqz a1,2f
  slli a1,a1,2
  mv a5,a0
  add a1,a0,a1
  li a0,0
  j 3f
1:
  lw a4,0(a5)
  add a0,a0,a4
3:
  addi a5,a5,4
  bne a5,a1,1b
  ret
2:
  li a0,0
  ret
