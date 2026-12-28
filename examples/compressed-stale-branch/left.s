.text
.globl example
.type example, @function
example:
  beqz a0,.+6
.option norvc
  addi a0,a0,1
.option rvc
  addi a0,a0,3
  ret
