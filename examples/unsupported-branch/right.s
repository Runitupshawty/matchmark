.text
.globl example
.type example, @function
example:
  .word 0x00050463 # beq a0,zero,+8
  addi a0,a0,1
  ret
