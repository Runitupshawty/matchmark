.text
.globl example
.type example, @function
example:
  li t0,0
  li t1,0
1:
  bgeu t1,a1,2f
  add t0,t0,t1
  addi t1,t1,1
  j 1b
2:
  mv a0,t0
  ret
