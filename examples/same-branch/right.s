.text
.globl example
.type example, @function
example:
  beqz a0,1f
  addi a0,a0,1
1:
  ret
