.text
.globl example
.type example, @function
example:
  li t0,32
  beqz a0,2f
1:
  srli a0,a0,1
  addi t0,t0,-1
  bnez a0,1b
2:
  mv a0,t0
  ret
