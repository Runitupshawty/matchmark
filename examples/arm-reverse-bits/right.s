.syntax unified
.cpu cortex-m0
.thumb
.align 2
@ swap single bits, then pairs, then groups of four, then reverse the bytes
ldr r2, =0x55555555
lsrs r1, r0, #1
ands r1, r2
ands r0, r2
lsls r0, r0, #1
orrs r0, r1
ldr r2, =0x33333333
lsrs r1, r0, #2
ands r1, r2
ands r0, r2
lsls r0, r0, #2
orrs r0, r1
ldr r2, =0x0f0f0f0f
lsrs r1, r0, #4
ands r1, r2
ands r0, r2
lsls r0, r0, #4
orrs r0, r1
rev r0, r0
bx lr
.ltorg
