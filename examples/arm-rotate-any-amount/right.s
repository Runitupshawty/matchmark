.syntax unified
.thumb
movs r2, #32
subs r2, r2, r1
movs r3, r0
lsls r3, r2
lsrs r0, r1
orrs r0, r3
bx lr
