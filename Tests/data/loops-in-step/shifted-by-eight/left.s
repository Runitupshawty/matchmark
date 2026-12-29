.text
.globl example
.type example, @function
example:
1:
  beqz a1,2f
  sw a2,0(a0)
  addi a0,a0,4
  addi a1,a1,-1
  j 1b
2:
  ret
