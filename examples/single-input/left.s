.text
.globl example
.type example, @function
example:
  lui t0,0x80000
  xor t0,a0,t0
  sltiu a0,t0,1
  ret

