.syntax unified
.thumb
movs r2, #1
ands r2, r0
movs r3, #1
ands r3, r1
ands r2, r3
movs r7, #1
lsrs r0, r7
movs r7, #1
lsrs r1, r7
adds r0, r0, r1
adds r0, r0, r2
bx lr
