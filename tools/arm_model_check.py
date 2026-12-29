#!/usr/bin/env python3
"""Record and verify Cortex-M0 execution with GNU binutils and QEMU."""
import argparse
import random
import struct
import subprocess
import tempfile
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / 'Tests/data/arm-execute.txt'
SEED = 0x41524d
COUNT = 208
TIMEOUT = 30


# The stack the results go to after each instruction: `sp` stays in RAM with room for them.
RAM_LOW, RAM_HIGH = 0x20000100, 0x20003f00


# Some mistakes show only with the smallest and the largest numbers.
EXTREMES = [0, 1, 0xffffffff, 0x80000000, 0x7fffffff]


def extreme_cases():
    """Every pair of the extreme numbers in two different registers for each operation on two registers, shifts by
    the amounts around 32 and 256, and each operation on one register with the extreme numbers."""
    rng = random.Random(SEED + 3)
    out = []

    def run(word, values, carry=None):
        regs = [rng.getrandbits(32) for _ in range(13)] + [rng.randrange(RAM_LOW, RAM_HIGH), rng.getrandbits(32)]
        for r, value in values.items():
            regs[r] = value
        # C is bit 1 of the flags
        flags = rng.randrange(16) if carry is None else rng.randrange(16) & ~2 | carry << 1
        out.append((word, flags, regs))

    pairs = [(x, y) for x in EXTREMES for y in EXTREMES]
    # ADDS and SUBS with three different registers
    for opcode in [0x1800, 0x1a00]:
        for x, y in pairs:
            d, n, m = rng.sample(range(8), 3)
            run(opcode | m << 6 | n << 3 | d, {n: x, m: y})
    # ANDS, EORS, TST, CMP, CMN, ORRS, BICS, MVNS, then SXTH, SXTB, UXTH, UXTB, REV, REV16 and REVSH, then MOV and
    # ADD with two registers below r8
    for opcode in [0x4000, 0x4040, 0x4200, 0x4280, 0x42c0, 0x4300, 0x4380, 0x43c0,
                   0xb200, 0xb240, 0xb280, 0xb2c0, 0xba00, 0xba40, 0xbac0, 0x4600, 0x4400]:
        for x, y in pairs:
            d, m = rng.sample(range(8), 2)
            run(opcode | m << 3 | d, {d: x, m: y})
    # CMP, ADD and MOV with a register from r8 up: the first, the second or both. `sp` has to stay in RAM.
    any_reg = [r for r in range(15) if r != 13]
    for opcode in [0x4500, 0x4400, 0x4600]:
        for i, (x, y) in enumerate(pairs):
            d = rng.choice(any_reg[8:] if i % 3 != 1 else any_reg[:8])
            m = rng.choice([r for r in (any_reg[8:] if i % 3 != 0 else any_reg[:8]) if r != d])
            run(opcode | (d >> 3) << 7 | m << 3 | (d & 7), {d: x, m: y})
    # ADCS and SBCS read C
    for opcode in [0x4140, 0x4180]:
        for x, y in pairs:
            for carry in (0, 1):
                d, m = rng.sample(range(8), 2)
                run(opcode | m << 3 | d, {d: x, m: y}, carry)
    # LSLS, LSRS, ASRS and RORS by a register: an amount of 0 keeps C
    for opcode in [0x4080, 0x40c0, 0x4100, 0x41c0]:
        for x in EXTREMES:
            for amount in [*EXTREMES, 31, 32, 33, 255, 256]:
                for carry in (0, 1):
                    d, m = rng.sample(range(8), 2)
                    run(opcode | m << 3 | d, {d: x, m: amount}, carry)
    for x in EXTREMES:
        # RSBS
        d, n = rng.sample(range(8), 2)
        run(0x4240 | n << 3 | d, {n: x})
        # ADDS and SUBS with a constant of three bits and two different registers
        for opcode in [0x1c00, 0x1e00]:
            for imm in (0, 1, 7):
                d, n = rng.sample(range(8), 2)
                run(opcode | imm << 6 | n << 3 | d, {n: x})
        # ADDS, SUBS and CMP with a constant of eight bits
        for opcode in [0x3000, 0x3800, 0x2800]:
            for imm in (0, 1, 127, 128, 255):
                d = rng.randrange(8)
                run(opcode | d << 8 | imm, {d: x})
        # LSLS, LSRS and ASRS by a constant: LSLS by 0 keeps C, and 0 stands for 32 in the other two
        for kind in range(3):
            for amount in (0, 1, 31):
                for carry in ((0, 1) if kind == 0 else (None,)):
                    d, m = rng.sample(range(8), 2)
                    run(kind << 11 | amount << 6 | m << 3 | d, {m: x}, carry)
    # MOVS reads no register
    for imm in (0, 1, 127, 128, 255):
        d = rng.randrange(8)
        run(0x2000 | d << 8 | imm, {})
    return out


def cases():
    rng = random.Random(SEED)
    others = random.Random(SEED + 1)
    corners = [0, 1, 0xffffffff, 0x80000000, 0x7fffffff, 31, 32, 33, 255, 256, 257]
    high_corners = [0, 1, 0xffffffff, 0x80000000, 0x7fffffff]

    def high():
        # r8 to r12, the value written to `sp` (often not a multiple of four), and `lr`
        values = [others.choice(high_corners) if others.randrange(4) == 0 else others.getrandbits(32)
                  for _ in range(5)]
        return values + [others.randrange(RAM_LOW, RAM_HIGH), others.getrandbits(32)]

    class Cases(list):
        def append(self, case):
            word, flags, regs = case
            super().append((word, flags, regs + high() if len(regs) == 8 else regs))

    out = Cases()
    for kind in range(9):
        for i in range(COUNT):
            d, n, m = rng.randrange(8), rng.randrange(8), rng.randrange(8)
            if i % 4 == 0: m = n
            if i % 4 == 1: d = n
            if i % 4 == 2: d = m
            regs = [rng.getrandbits(32) for _ in range(8)]
            if i < 121:
                regs[n], regs[m] = corners[i % 11], corners[i // 11]
            if kind == 0: word = 0x1800 | m << 6 | n << 3 | d
            elif kind == 1: word = 0x1a00 | m << 6 | n << 3 | d
            elif kind == 2: word = 0x2000 | d << 8 | (i % 256)
            elif kind == 3: word = 0x4000 | m << 3 | d
            else: word = [0x40c0, 0x4040, 0x4300, 0x4380, 0x43c0][kind - 4] | m << 3 | d
            if kind >= 3 and i < 121:
                regs[d], regs[m] = corners[i % 11], corners[i // 11]
            out.append((word, i % 16, regs))
    for kind in range(5):
        for i in range(COUNT):
            d, n = rng.randrange(8), rng.randrange(8)
            if i % 2 == 0 or kind in (2, 3): n = d
            imm = i % 8 if kind < 2 else ([0, 1, 2, 127, 128, 254, 255][i % 7] if i < 168 else rng.randrange(256))
            regs = [rng.getrandbits(32) for _ in range(8)]
            values = [0, 1, 0x7fffffff, 0x80000000, 0xffffffff, imm, (imm - 1) & 0xffffffff, imm + 1]
            regs[n] = values[(i // (8 if kind < 2 else 7)) % len(values)]
            if kind == 0: word = 0x1c00 | imm << 6 | n << 3 | d
            elif kind == 1: word = 0x1e00 | imm << 6 | n << 3 | d
            elif kind == 2: word = 0x3000 | d << 8 | imm
            elif kind == 3: word = 0x3800 | d << 8 | imm
            else: word = 0x4240 | n << 3 | d
            out.append((word, i % 16, regs))
    for kind in range(3):
        for i in range(COUNT):
            d, m = rng.randrange(8), rng.randrange(8)
            amount, turn = i % 32, i + i // 32  # so that no amount always has the same flags or registers
            if turn % 2 == 0: m = d
            n = amount if kind == 0 or amount != 0 else 32
            bit = 32 - n if kind == 0 and n else (n - 1 if n else 0)
            regs = [rng.getrandbits(32) for _ in range(8)]
            values = [1 << bit, 0xffffffff ^ (1 << bit), 0x80000000,
                      0x7fffffff, 1, 0xffffffff, rng.getrandbits(32)]
            regs[m] = values[i // 32]
            word = kind << 11 | amount << 6 | m << 3 | d
            out.append((word, turn % 16, regs))
    high_pairs = [(n, m) for n in range(15) for m in range(15) if n >= 8 or m >= 8]
    mixed = [(n, m) for n, m in high_pairs if (n < 8) != (m < 8)]
    for kind in range(5):
        for i in range(COUNT):
            n, m = rng.sample(range(8), 2)
            regs = [rng.getrandbits(32) for _ in range(8)]
            x, y = rng.getrandbits(32), rng.getrandbits(32)
            group = i // 16
            imm = {3: 0, 4: 1, 5: 1, 6: 255, 8: 1}.get(group, i % 256)
            if group == 0: y = x
            elif group == 1: y = (x + 1) & 0xffffffff
            elif group == 2: y = (x - 1) & 0xffffffff
            elif group == 3: x, y = 0, 0
            elif group == 4: x, y = 0, 1
            elif group == 5: x, y = 0x80000000, 1
            elif group == 6: x, y = 0x7fffffff, 0xffffffff
            elif group == 7: x, y = 0x80000000, 0x80000000
            elif group == 8: x, y = 0xffffffff, 1
            elif group == 9: y = (-x) & 0xffffffff
            elif group == 10: x, y = 0xaaaaaaaa, 0x55555555
            elif group == 12: m = n
            if kind == 0:
                values = [imm, (imm + 1) & 0xffffffff, (imm - 1) & 0xffffffff, 0, 0,
                          0x80000000, 0x7fffffff, 0x80000000, 0xffffffff, (-imm) & 0xffffffff,
                          0xaaaaaaaa, x, imm]
                regs[n] = values[group]
                word = 0x2800 | n << 8 | imm
            elif kind < 4:
                regs[n], regs[m] = x, y
                word = [0, 0x4280, 0x42c0, 0x4200][kind] | m << 3 | n
            else:
                n, m = high_pairs[i] if i < len(high_pairs) else mixed[i - len(high_pairs)]
                regs = regs + high()
                regs[13] &= ~3
                if (n < 8) != (m < 8):
                    big, lo = (m, n) if n < 8 else (n, m)
                    v = regs[big]
                    regs[lo] = [v, (v + 1) & 0xffffffff, (v - 1) & 0xffffffff,
                                0, 0x80000000, 0x7fffffff][i % 6]
                word = 0x4500 | (n >> 3) << 7 | m << 3 | (n & 7)
            out.append((word, i % 16, regs))
    amounts = [0, 1, 2, 15, 16, 30, 31, 32, 33, 48, 63, 64, 65, 128, 224, 255]
    for kind in range(3):
        for i in range(COUNT):
            amount, group = amounts[i % 16], i // 16
            bit = (32 - amount if 1 <= amount <= 32 else 0) if kind == 0 else (
                min(amount, 32) - 1 if kind == 1 and amount else (amount - 1) % 32 if kind == 2 else 0)
            regs = [rng.getrandbits(32) for _ in range(8)]
            values = [1 << bit, 0xffffffff ^ (1 << bit), 0x80000000, 0x7fffffff, 1,
                      0xffffffff, 0xfffffffe, 0, *[rng.getrandbits(32) for _ in range(4)]]
            d, m = rng.sample(range(8), 2)
            regs[d] = values[group] if group < 12 else amount
            regs[m] = amount | ((rng.getrandbits(24) << 8) if group % 2 else 0)
            if group == 12:
                d = m = 3
                regs[d] = amount
            word = [0x4080, 0x4100, 0x41c0][kind] | m << 3 | d
            out.append((word, (i + i // 16) % 16, regs))
    extremes = [0, 1, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff]
    for kind in range(2):
        for i in range(COUNT):
            d, m = rng.sample(range(8), 2)
            regs = [rng.getrandbits(32) for _ in range(8)]
            # C is bit 1 of the flags: every case comes once with it clear and once with it set
            flags = rng.randrange(16) & ~2 | (i % 2) << 1
            pair = i // 2
            if pair < 49:
                regs[d], regs[m] = extremes[pair % 7], extremes[pair // 7]
            elif pair < 56:
                d = m
                regs[d] = extremes[pair - 49]
            elif pair < 80:
                x = rng.getrandbits(32)
                # the sum of x and y, or their difference, is on the edge where C changes
                y = [~x, -x, x, x + 1, x - 1, x ^ 0x80000000][pair % 6] & 0xffffffff
                regs[d], regs[m] = x, y
            word = [0x4140, 0x4180][kind] | m << 3 | d
            out.append((word, flags, regs))
    # values around the sign bit of a byte and of a halfword, and values whose bytes all differ
    bytes_corners = [0, 1, 0x7f, 0x80, 0xff, 0x100, 0x7fff, 0x8000, 0xffff, 0x10000, 0x7f80, 0x807f, 0x800000,
                     0x80000000, 0xffffffff, 0x7fffffff, 0x01020304, 0x80402010, 0xf0e0d0c0, 0x55aa55aa,
                     0xaa55aa55, 0xf0, 0xffffff00, 0xffff0000, 0x00ff00ff, 0xff00ff00]
    # SXTH, SXTB, UXTH, UXTB, REV, REV16 and REVSH
    for opcode in [0xb200, 0xb240, 0xb280, 0xb2c0, 0xba00, 0xba40, 0xbac0]:
        for i in range(COUNT):
            d, m = rng.sample(range(8), 2)
            regs = [rng.getrandbits(32) for _ in range(8)]
            if i % 2 == 1: d = m
            if i < 2 * len(bytes_corners): regs[m] = bytes_corners[i // 2]
            elif i < 2 * len(bytes_corners) + 64: regs[m] = 1 << (i - 2 * len(bytes_corners)) // 2
            out.append((opcode | m << 3 | d, i % 16, regs))
    # MOV and ADD with every pair of registers from r0 to r14, ADD once more with values on the edge of a carry,
    # and NOP. A result in `sp` lands in RAM, from a value that is often not a multiple of four.
    pairs = [(d, m) for d in range(15) for m in range(15)]
    for kind in range(3):
        for d, m in pairs:
            regs = [rng.getrandbits(32) for _ in range(8)] + high()
            target = others.randrange(RAM_LOW, RAM_HIGH)
            if kind == 0:
                word = 0x4600 | (d >> 3) << 7 | m << 3 | (d & 7)
                if d == 13: regs[m] = target
            else:
                word = 0x4400 | (d >> 3) << 7 | m << 3 | (d & 7)
                if kind == 2 and d != 13 and m != 13:
                    x = others.getrandbits(32)
                    regs[d], regs[m] = x, [(-x), (~x), 0x80000000 - x, 1, 0][others.randrange(5)] & 0xffffffff
                if d == 13 and m == 13:
                    # twice `sp` is in RAM: `sp` is half of it, or half of it plus 0x80000000
                    regs[13] = (target >> 1) | (others.randrange(2) << 31) | others.randrange(4)
                elif d == 13:
                    regs[m] = (target - (regs[13] & ~3)) & 0xffffffff
            out.append((word, others.randrange(16), regs))
    for i in range(16):
        out.append((0xbf00, i, [rng.getrandbits(32) for _ in range(8)]))
    out.extend(extreme_cases())
    return out


def load_cases():
    """`ldr Rt, [pc, #4 * offset]` after 0 to 3 `nop`s from a multiple of four, then a branch over the words."""
    rng = random.Random(SEED + 2)
    out = []
    for before in range(4):
        for i in range(64):
            t = i % 8
            offset = [0, 1, 2, 3][i % 4] if i < 32 else (255 - i % 4 if i >= 60 else rng.randrange(256))
            first = (2 * before + 4) // 4 * 2 + 2 * offset
            # every third case ends the list with the loaded word
            length = first + 2 - (before + 2) + (0 if i % 3 == 0 else rng.randrange(4))
            code = [0xbf00] * before + [0x4800 | t << 8 | offset, 0xe000 | (length - 1)]
            code += [rng.getrandbits(16) for _ in range(length)]
            regs = [rng.getrandbits(32) for _ in range(13)] + [rng.randrange(RAM_LOW, RAM_HIGH), rng.getrandbits(32)]
            out.append(((before, code), rng.randrange(16), regs))
    return out


def output(command):
    result = subprocess.run(command, check=True, capture_output=True, timeout=TIMEOUT)
    return result.stderr if command[0] == 'qemu-system-arm' else result.stdout


def program(batch, destination, block=lambda word: [f'.hword {word}']):
    lines = ['.syntax unified', '.cpu cortex-m0', '.thumb', '.section .vectors,"a"',
             '.word 0x20004000', '.word start + 1', '.text', '.thumb_func', 'start:',
             'movs r0, #1', 'ldr r1, =open_args', 'bkpt 0xab', 'ldr r1, =0x20000000', 'str r0, [r1]',
             'movs r0, #68', 'str r0, [r1, #8]']
    for word, flags, regs in batch:
        # r8 to r12, `sp` and `lr` first; `sp` as the processor holds it goes to memory, as it is before
        names = ['r8', 'r9', 'r10', 'r11', 'r12', 'sp', 'lr']
        for r in range(8, 15): lines += [f'ldr r0, ={regs[r]}', f'mov {names[r - 8]}, r0']
        lines += ['mov r0, sp', 'ldr r1, =0x20000010', 'str r0, [r1]']
        for r in range(8): lines += [f'ldr r{r}, ={regs[r]}']
        lines += [f'ldr r0, ={flags << 28}', 'msr APSR_nzcvq, r0', f'ldr r0, ={regs[0]}',
                  *block(word), 'push {r0-r7}', 'mrs r0, APSR',
                  'mov r1, r8', 'mov r2, r9', 'mov r3, r10', 'mov r4, r11', 'mov r5, r12',
                  'mov r6, sp', 'adds r6, #32', 'mov r7, lr', 'push {r1-r7}', 'push {r0}',
                  'ldr r1, =0x20000010', 'ldr r0, [r1]', 'push {r0}',
                  'mov r2, sp', 'ldr r1, =0x20000000', 'str r2, [r1, #4]',
                  'movs r0, #5', 'bkpt 0xab', 'ldr r0, =0x20004000', 'mov sp, r0', 'b 1f', '.ltorg', '1:']
    lines += ['ldr r0, =0x18', 'ldr r1, =0x20026', 'bkpt 0xab', 'b .', '.ltorg',
              '.align 2', f'open_args: .word name, 4, {len(str(destination))}', 'args: .word 0, 0, 64',
              f'name: .asciz "{destination}"']
    return '\n'.join(lines) + '\n'


def execute(all_cases, block=lambda word: [f'.hword {word}'], head=lambda word: [word]):
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for start in range(0, len(all_cases), 32):
            batch = all_cases[start:start+32]
            source, obj, elf = (folder / n for n in ('test.s', 'test.o', 'test.elf'))
            destination = folder / 'out.bin'
            source.write_text(program(batch, destination, block))
            output(['arm-none-eabi-as', '-mcpu=cortex-m0', '-mthumb', '-o', str(obj), str(source)])
            (folder / 'link.ld').write_text('SECTIONS { . = 0; .vectors : { *(.vectors) } .text : { *(.text) } }')
            output(['arm-none-eabi-ld', '-T', str(folder / 'link.ld'), '-o', str(elf), str(obj)])
            output(['qemu-system-arm', '-M', 'microbit', '-nographic', '-monitor', 'none',
                           '-semihosting', '-kernel', str(elf)])
            sent = destination.read_bytes()
            if len(sent) != 68 * len(batch):
                raise RuntimeError(f'QEMU sent {len(sent)} bytes for {len(batch)} cases')
            for i, (word, flags, regs) in enumerate(batch):
                # `sp` before, the flags, r8 to r12, `sp` and `lr` after, and r0 to r7 after
                actual = struct.unpack_from('<17I', sent, i * 68)
                before = [*regs[:13], actual[0], regs[14]]
                rows.append([*head(word), flags, *before, actual[1] >> 28, *actual[9:], *actual[2:9]])
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows)



def return_cases():
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        destination = folder / 'return.bin'
        for odd in (0, 1):
            source = folder / 'return.s'
            source.write_text(f""".syntax unified
.cpu cortex-m0
.thumb
.section .vectors,"a"
.word 0x20004000, start, 0, fault
.text
.thumb_func
start:
 movs r0, #1
 ldr r1, =open_args
 bkpt 0xab
 ldr r1, =0x20000000
 str r0, [r1]
 movs r0, #12
 str r0, [r1, #8]
 ldr r2, =target
 movs r3, #{odd}
 orrs r2, r3
 str r2, [r1, #16]
 mov lr, r2
 .hword 0x4770
 b .
.align 2
target:
 movs r0, #1
 b done
.thumb_func
fault:
 movs r0, #2
done:
 ldr r1, =0x20000000
 str r0, [r1, #12]
 ldr r0, =target
 str r0, [r1, #20]
 adds r1, #12
 mov r2, r1
 subs r1, #12
 str r2, [r1, #4]
 movs r0, #5
 bkpt 0xab
 ldr r0, =0x18
 ldr r1, =0x20026
 bkpt 0xab
 b .
.ltorg
.align 2
open_args: .word name, 4, {len(str(destination))}
name: .asciz "{destination}"
""")
            (folder / 'link.ld').write_text('SECTIONS { . = 0; .vectors : { *(.vectors) } .text : { *(.text) } }')
            output(['arm-none-eabi-as', '-mcpu=cortex-m0', '-mthumb', '-o', str(folder/'return.o'), str(source)])
            output(['arm-none-eabi-ld', '-T', str(folder/'link.ld'), '-o', str(folder/'return.elf'), str(folder/'return.o')])
            output(['qemu-system-arm', '-M', 'microbit', '-nographic', '-monitor', 'none',
                    '-semihosting', '-kernel', str(folder/'return.elf')])
            data = destination.read_bytes()
            if len(data) != 12: raise RuntimeError(f'bad return record: {len(data)} bytes')
            status, lr, target = struct.unpack('<3I', data)
            if status != (1 if odd else 2) or lr != target + odd:
                raise RuntimeError(f'bad return behavior: {status}, {lr:#x}, {target:#x}')
            rows.append([lr, status, target])
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows)

# A branch stands in a block of `udf`, so that the place where the run goes on shows in the fault that follows.
UDF = 0xde00
BLOCKS, BLOCK_SIZE = 0x8000, 0x1400


def jumps(all_cases):
    """Run one halfword at place `index` of a block of `udf` for each case, and give what the fault after it says:
    whether the processor was still in the Thumb state, the address, the flags, and r0 to r14."""
    out = []
    for start in range(0, len(all_cases), 32):
        batch = all_cases[start:start+32]
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            destination = folder / 'out.bin'
            lines = ['.syntax unified', '.cpu cortex-m0', '.thumb', '.section .vectors,"a"',
                     '.word 0x20004000, start + 1, 0, fault + 1', '.text', '.thumb_func', 'start:',
                     'movs r0, #1', 'ldr r1, =open_args', 'bkpt 0xab', 'ldr r1, =0x20000000', 'str r0, [r1]',
                     'ldr r0, =0x20000010', 'str r0, [r1, #4]', 'movs r0, #68', 'str r0, [r1, #8]',
                     'movs r0, #0', 'str r0, [r1, #12]', 'b case0', '.thumb_func', 'fault:',
                     # r4 to r11, then what the fault left on the stack: r0 to r3, r12, lr, the address and the
                     # flags; then where that ended
                     'mov r0, sp', 'ldr r1, =0x20000010', 'stmia r1!, {r4-r7}',
                     'mov r4, r8', 'mov r5, r9', 'mov r6, r10', 'mov r7, r11', 'stmia r1!, {r4-r7}',
                     'ldmia r0!, {r4-r7}', 'stmia r1!, {r4-r7}', 'ldmia r0!, {r4-r7}', 'stmia r1!, {r4-r7}',
                     'str r0, [r1]', 'ldr r0, =0x20004000', 'mov sp, r0',
                     'ldr r1, =0x20000000', 'movs r0, #5', 'bkpt 0xab',
                     # return from the fault to the next case
                     'ldr r1, =0x20000000', 'ldr r2, [r1, #12]', 'adds r2, #4', 'str r2, [r1, #12]',
                     'ldr r3, =table', 'ldr r4, [r3, r2]', 'sub sp, #32', 'str r4, [sp, #24]',
                     'ldr r4, =0x01000000', 'str r4, [sp, #28]', 'ldr r0, =0xfffffff9', 'bx r0', '.ltorg']
            blocks = ['.section .blocks,"a"']
            for i, (word, index, flags, regs) in enumerate(batch):
                lines.append(f'case{i}:')
                for r in range(8, 13): lines += [f'ldr r0, ={regs[r]}', f'mov r{r}, r0']
                lines += [f'ldr r0, ={regs[14]}', 'mov lr, r0', f'ldr r0, ={regs[13] - 8}', 'mov sp, r0']
                # `pop` sets r0 and goes to the block without touching the flags
                lines += [f'ldr r1, ={regs[0]}', 'str r1, [r0]', f'ldr r1, ={BLOCKS + i * BLOCK_SIZE + 2 * index + 1}',
                          'str r1, [r0, #4]', f'ldr r0, ={flags << 28}', 'msr APSR_nzcvq, r0']
                for r in range(1, 8): lines += [f'ldr r{r}, ={regs[r]}']
                lines += ['pop {r0, pc}', '.ltorg']
                blocks += [f'.fill {index}, 2, {UDF}', f'.hword {word}', f'.fill {BLOCK_SIZE // 2 - index - 1}, 2, {UDF}']
            lines += [f'case{len(batch)}:', 'ldr r0, =0x18', 'ldr r1, =0x20026', 'bkpt 0xab', 'b .', '.ltorg',
                      '.align 2', *(f'table{"" if i == 0 else i}: .word case{i}' for i in range(len(batch) + 1)),
                      f'open_args: .word name, 4, {len(str(destination))}', f'name: .asciz "{destination}"']
            source, obj, elf, script = (folder / n for n in ('test.s', 'test.o', 'test.elf', 'link.ld'))
            source.write_text('\n'.join(lines + blocks) + '\n')
            script.write_text('SECTIONS { . = 0; .vectors : { *(.vectors) } .text : { *(.text) } '
                              f'. = {BLOCKS}; .blocks : {{ *(.blocks) }} }}')
            output(['arm-none-eabi-as', '-mcpu=cortex-m0', '-mthumb', '-o', str(obj), str(source)])
            output(['arm-none-eabi-ld', '-T', str(script), '-o', str(elf), str(obj)])
            output(['qemu-system-arm', '-M', 'microbit', '-nographic', '-monitor', 'none',
                    '-semihosting', '-kernel', str(elf)])
            sent = destination.read_bytes()
            if len(sent) != 68 * len(batch):
                raise RuntimeError(f'QEMU sent {len(sent)} bytes for {len(batch)} cases')
            for i in range(len(batch)):
                w = struct.unpack_from('<17I', sent, i * 68)
                # the stack was moved by four more if it did not end at a multiple of eight
                stack = w[16] + (w[15] >> 9 & 1) * 4
                out.append((w[15] >> 24 & 1, w[14], w[15] >> 28, [*w[8:12], *w[:8], w[12], stack, w[13]]))
    return out


def jump_registers(rng):
    return [rng.getrandbits(32) for _ in range(13)] + [rng.randrange(RAM_LOW, RAM_HIGH, 4), rng.getrandbits(32)]


def branch_cases():
    """`b<c>` with every condition and all sixteen flags, and `b`: the halfword, its place in the code, the number
    of halfwords of code, the flags and the registers. A branch to itself does not end, so it is left out."""
    rng = random.Random(SEED + 4)
    out = []

    def run(word, offset, flags):
        # sometimes the code begins or ends with the place that the branch goes to
        index = max(0, -(offset + 2)) + rng.choice([0, 0, 1, 2])
        length = max(index + 2, index + offset + 3) + rng.choice([0, 0, 1, 2])
        out.append((word, index, length, flags, jump_registers(rng)))

    offsets = [0, 1, 2, 63, 64, 126, 127, -3, -4, -5, -64, -65, -127, -128]
    for condition in range(14):
        for flags in range(16):
            offset = offsets[(condition + flags) % len(offsets)]
            run(0xd000 | condition << 8 | offset & 0xff, offset, flags)
    for i, offset in enumerate([-1, 0, 1, 2, 127, 128, 511, 512, 1022, 1023, -3, -4, -128, -129, -512, -513, -1023,
                                -1024, *(rng.choice([-1, 1]) * rng.randrange(3, 1023) for _ in range(14))]):
        run(0xe000 | offset & 0x7ff, offset, i % 16)
    return out


def bx_cases():
    """`bx` with each register from r0 to r14, with odd and even addresses. `sp` cannot hold an odd one."""
    rng = random.Random(SEED + 5)
    out = []
    for m in range(15):
        for low_bits in range(4):
            regs = jump_registers(rng)
            if m != 13:
                regs[m] = BLOCKS + (rng.randrange(8, BLOCK_SIZE) & ~3) + low_bits
            out.append((0x4700 | m << 3, 0, rng.randrange(16), regs))
    return out


def branch_records():
    cases = branch_cases()
    rows = []
    for i, ((word, index, length, flags, regs), (thumb, address, after, final)) in enumerate(
            zip(cases, jumps([(w, i, f, r) for w, i, _, f, r in cases]))):
        place, odd = divmod(address - BLOCKS - i % 32 * BLOCK_SIZE, 2)
        if not thumb or odd:
            raise RuntimeError(f'{word:#x} went to {address:#x}')
        rows.append([word, index, length, flags, *regs, place, after, *final])
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows)


def bx_records():
    cases = bx_cases()
    # 1 for a return and 2 for a fault, as in the records of `bx lr`
    return ''.join(' '.join(map(str, [word, flags, *regs, 1 if thumb else 2, address, after, *final])) + '\n'
                   for (word, _, flags, regs), (thumb, address, after, final) in zip(cases, jumps(cases)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['record', 'verify'])
    mode = parser.parse_args().mode
    result = execute(cases())
    returns = return_cases()
    # a line starts with the index of the load and the number of halfwords of code from a multiple of four
    # the constants loaded before the code go to a pool in front of it, which the words would put out of reach
    loads = execute(load_cases(),
                    lambda word: ['b 2f', '.ltorg', '.balign 4', '2:', *(f'.hword {w}' for w in word[1])],
                    lambda word: [word[0], len(word[1]), *word[1]])
    records = {'arm-execute.txt': result, 'arm-return.txt': returns, 'arm-load.txt': loads,
               'arm-branch.txt': branch_records(), 'arm-bx.txt': bx_records()}
    for name, text in records.items():
        if mode == 'record':
            DATA.with_name(name).write_text(text)
        elif DATA.with_name(name).read_text() != text:
            raise SystemExit(f'QEMU results differ from the recording {name}')
    print(f'{sum(text.count(chr(10)) for text in records.values())} QEMU executions')


if __name__ == '__main__': main()
