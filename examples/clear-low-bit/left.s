.text
.globl example
.type example, @function
example:
  addi t0,a0,-1
  and a0,a0,t0
  ret

