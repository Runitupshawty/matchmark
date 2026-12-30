.text
.globl example
.type example, @function
example:
  ble a1,zero,.L5
  mv a4,a0
  slli a1,a1,2
  add a3,a0,a1
  li a0,0
  li a2,7
.L4:
  lw a5,0(a4)
  sub a5,a5,a2
  seqz a5,a5
  add a0,a0,a5
  addi a4,a4,4
  bne a4,a3,.L4
  ret
.L5:
  li a0,0
  ret
