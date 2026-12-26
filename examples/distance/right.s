.text
.globl example
.type example, @function
example:
  bgeu a0,a1,1f
  sub a0,a1,a0
  j 2f
1:
  sub a0,a0,a1
2:
  ret
