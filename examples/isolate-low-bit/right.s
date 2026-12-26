.text
.globl example
.type example, @function
example:
  addi t0,a0,-1
  not t0,t0
  and a0,a0,t0
  ret

