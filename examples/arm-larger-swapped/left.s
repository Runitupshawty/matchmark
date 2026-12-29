.syntax unified
.thumb
cmp r0, r1
bge done
mov r0, r1
done:
bx lr
