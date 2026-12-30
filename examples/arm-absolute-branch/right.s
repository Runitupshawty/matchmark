.syntax unified
.thumb
asrs r1, r0, #31
adds r0, r0, r1
eors r0, r1
bx lr
