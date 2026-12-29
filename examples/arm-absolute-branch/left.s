.syntax unified
.thumb
cmp r0, #0
bge done
rsbs r0, r0, #0
done:
bx lr
