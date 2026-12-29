.text
.globl example
.type example, @function
example:
  srli a5,a2,16
  lui a4,0x12345
  bne a2,a4,1f
  li a5,0
1:
  beqz a1,2f
  sh a2,0(a0)
  sh a5,2(a0)
  addi a0,a0,4
  addi a1,a1,-1
  j 1b
2:
  ret
