/**
 * Copyright (c) 2020 Raspberry Pi (Trading) Ltd.
 *
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Copyright 2020 (c) 2020 Raspberry Pi (Trading) Ltd.
 *
 * Redistribution and use in source and binary forms, with or without modification, are permitted provided that the
 * following conditions are met:
 *
 * 1. Redistributions of source code must retain the above copyright notice, this list of conditions and the following
 *    disclaimer.
 *
 * 2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following
 *    disclaimer in the documentation and/or other materials provided with the distribution.
 *
 * 3. Neither the name of the copyright holder nor the names of its contributors may be used to endorse or promote products
 *    derived from this software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES,
 * INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
 * DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
 * SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
 * SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY,
 * WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
 * THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

/*
 * reverse32 from bootrom/bit_functions.S of the Raspberry Pi RP2040 boot ROM
 * (github.com/raspberrypi/pico-bootrom-rp2040, commit ef22cd8ede5bc007f81d7f2416b48db90f313434,
 * lines 71 to 98), without the preprocessor lines and with `.ltorg` behind `bx lr`, where the
 * assembler puts the two constants.
 */
.cpu cortex-m0
.thumb
.align 2
.global reverse32
.type reverse32,%function
.thumb_func
reverse32:
  	ldr	r2, =#0xcccccccc
  	lsr r1, r2, #1
  	eor r1, r2
  	lsl	r3, r0, #1
  	and	r3, r1
  	and r0, r1
  	lsr r0, #1
  	orr	r0, r3
  	lsl	r3, r0, #2
  	and	r3, r2
  	and	r0, r2
  	lsr	r0, r0, #2
  	orr	r3, r0
  	ldr	r2, =#0xf0f0f0f0
  	lsl	r0, r3, #4
  	and	r0, r2
  	and	r3, r2
  	lsr	r3, r3, #4
  	orr	r0, r3
  	rev	r0, r0
  	bx	lr
.ltorg
