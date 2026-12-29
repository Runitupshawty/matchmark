.text
.globl example
.type example, @function
example:
  ble a1,zero,.L5
  slli a1,a1,2
  mv a4,a0
  add a1,a0,a1
  li a0,0
.L4:
  lw a5,0(a4)
  addi a4,a4,4
  addi a5,a5,-7
  seqz a5,a5
  add a0,a0,a5
  bne a1,a4,.L4
  ret
.L5:
  li a0,0
  ret
