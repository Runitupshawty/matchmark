.text
.globl example
.type example, @function
example:
  li t0,32
  srli t1,a0,16
  beqz t1,1f
  addi t0,t0,-16
  mv a0,t1
1:
  srli t1,a0,8
  beqz t1,1f
  addi t0,t0,-8
  mv a0,t1
1:
  srli t1,a0,4
  beqz t1,1f
  addi t0,t0,-4
  mv a0,t1
1:
  srli t1,a0,2
  beqz t1,1f
  addi t0,t0,-2
  mv a0,t1
1:
  srli t1,a0,1
  beqz t1,1f
  addi a0,t0,-2
  ret
1:
  sub a0,t0,a0
  ret
