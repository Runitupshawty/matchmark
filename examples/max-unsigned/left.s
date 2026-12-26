.text
.globl example
.type example, @function
example:
  sltu t0,a0,a1
  neg t0,t0
  xor t1,a0,a1
  and t1,t1,t0
  xor a0,a0,t1
  ret

