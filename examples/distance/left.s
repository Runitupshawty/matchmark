.text
.globl example
.type example, @function
example:
  bltu a0,a1,1f
  sub a0,a0,a1
  j 2f
1:
  sub a0,a1,a0
2:
  ret
