.text
.globl example
.type example, @function
example:
  andi a1,a1,15
  li a0,0
  srli t0,a1,0
  andi t0,t0,1
  neg t0,t0
  slli t1,a1,0
  and t0,t0,t1
  add a0,a0,t0
  srli t0,a1,1
  andi t0,t0,1
  neg t0,t0
  slli t1,a1,1
  and t0,t0,t1
  add a0,a0,t0
  srli t0,a1,2
  andi t0,t0,1
  neg t0,t0
  slli t1,a1,2
  and t0,t0,t1
  add a0,a0,t0
  srli t0,a1,3
  andi t0,t0,1
  neg t0,t0
  slli t1,a1,3
  and t0,t0,t1
  add a0,a0,t0
  ret
