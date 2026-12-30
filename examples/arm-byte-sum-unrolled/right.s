.syntax unified
.thumb
uxtb r3, r0
lsrs r0, r0, #8
uxtb r1, r0
adds r3, r3, r1
lsrs r0, r0, #8
uxtb r1, r0
adds r3, r3, r1
lsrs r0, r0, #8
adds r0, r0, r3
bx lr
