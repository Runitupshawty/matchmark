.syntax unified
.thumb
cmp r1, r0
blt done
mov r0, r1
done:
bx lr
