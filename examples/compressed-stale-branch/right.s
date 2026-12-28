.text
.globl example
.type example, @function
example:
  beqz a0,.+6
  addi a0,a0,1
  addi a0,a0,3
  ret
