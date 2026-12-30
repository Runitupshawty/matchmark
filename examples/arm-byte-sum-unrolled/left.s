.syntax unified
.thumb
movs r2, #4
movs r3, #0
again:
uxtb r1, r0
adds r3, r3, r1
lsrs r0, r0, #8
subs r2, #1
bne again
movs r0, r3
bx lr
