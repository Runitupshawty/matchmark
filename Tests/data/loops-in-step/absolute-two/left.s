.text
.globl example
.type example, @function
example:
  li a2,0
1:
  beqz a1,2f
  lw a5,0(a0)
  bgez a5,3f
  neg a5,a5
3:
  add a2,a2,a5
  addi a0,a0,4
  addi a1,a1,-1
  j 1b
2:
  mv a0,a2
  ret
