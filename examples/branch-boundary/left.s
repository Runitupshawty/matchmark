.text
.globl example
.type example, @function
example:
  blt a0,a1,1f
  li a0,0
  ret
1:
  li a0,1
  ret
