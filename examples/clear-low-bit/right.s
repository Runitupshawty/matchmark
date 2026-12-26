.text
.globl example
.type example, @function
example:
  neg t0,a0
  not t0,t0
  and a0,a0,t0
  ret

