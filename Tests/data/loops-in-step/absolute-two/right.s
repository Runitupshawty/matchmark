.text
.globl example
.type example, @function
example:
  li a2,0
1:
  beqz a1,2f
  lw a5,0(a0)
  lw a6,4(a0)
  srai a3,a5,31
  xor a5,a5,a3
  sub a5,a5,a3
  add a2,a2,a5
  bltz a6,3f
  add a2,a2,a6
  j 4f
3:
  sub a2,a2,a6
4:
  addi a0,a0,8
  addi a1,a1,-2
  j 1b
2:
  mv a0,a2
  ret
