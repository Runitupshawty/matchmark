.text
.globl example
.type example, @function
example:
1:
  beqz a2,2f
  sb a1,0(a0)
  addi a0,a0,1
  addi a2,a2,-1
  j 1b
2:
  ret
