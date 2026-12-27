.syntax unified
.thumb
movs r2, #0
adds r2, r2, r0
ands r2, r1
subs r0, r0, r2
subs r1, r1, r2
adds r0, r0, r1
bx lr
