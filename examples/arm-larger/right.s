.syntax unified
.thumb
cmp r0, r1
bcs done
mov r0, r1
done:
bx lr
