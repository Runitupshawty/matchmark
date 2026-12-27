.syntax unified
.thumb
adds r2, r0, r1
movs r3, #255
adds r3, r0, r3
subs r3, r3, r3
adds r3, r3, r0
ands r3, r1
adds r3, r3, r3
subs r0, r2, r3
bx lr
