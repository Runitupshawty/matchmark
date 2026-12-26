.text
.globl example
.type example, @function
example:
  bgez a0,1f
  neg a0,a0
1:
  ret
