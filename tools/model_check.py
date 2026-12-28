#!/usr/bin/env python3
"""Records what GNU objdump and QEMU make of RV32IM instructions and their 16-bit forms.

Tests/ModelCheck.lean compares the processor model with these records.

    python3 tools/model_check.py record    write Tests/data/ anew
    python3 tools/model_check.py verify    record again and compare with Tests/data/

record-memory and verify-memory do the same for the loads and stores alone, record-halves and
verify-halves for the 16-bit instructions alone. Those need nothing but binutils.
record-half-runs and verify-half-runs record and check the 16-bit calculations on QEMU.

Needs the RISC-V versions of GNU binutils and GCC, and QEMU. docs/model-check.md has the details.
"""

import argparse
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / "Tests" / "data"
SEED = 0x4D415443
WORDS = 22000
RUNS_PER_OPERATION = 200
TOOLS = ["riscv64-elf-objdump", "riscv64-elf-as", "riscv64-elf-gcc", "qemu-system-riscv32"]

# The numbers of the operations are their places here and in `ops` in Tests/ModelCheck.lean.
OPERATIONS = ["add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and"]
# The M extension, in the order of `funct3`.
MULTIPLY_AND_DIVIDE = ["mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu"]
FIRST_M = len(OPERATIONS)
OPERATIONS += MULTIPLY_AND_DIVIDE
WITH_CONSTANT = {
    "addi": "add",
    "slli": "sll",
    "slti": "slt",
    "sltiu": "sltu",
    "xori": "xor",
    "srli": "srl",
    "srai": "sra",
    "ori": "or",
    "andi": "and",
}

# The kinds of instruction in decode.txt.
UNCOVERED, REGISTER, CONSTANT, LUI, RET, BRANCH, JUMP, LOAD, STORE = range(9)
LOADS = ["lb", "lbu", "lh", "lhu", "lw"]
STORES = ["sb", "sh", "sw"]
BRANCHES = ["beq", "bne", "blt", "bge", "bltu", "bgeu"]

RET_WORD = 0x00008067
RAM = 0x80000000
RESULTS = 0x80400000
SERIAL_PORT = 0x10000000
POWER_OFF = 0x100000
BLOCK = 32 * 4
# Loads and stores: the instructions as (name, opcode, funct3), and the memory each run looks at.
MEMORY = [("lb", 0x03, 0), ("lbu", 0x03, 4), ("lh", 0x03, 1), ("lhu", 0x03, 5), ("lw", 0x03, 2),
          ("sb", 0x23, 0), ("sh", 0x23, 1), ("sw", 0x23, 2)]
MEMORY_RUNS = 256
WINDOWS = RAM + 0x600000
WINDOW = 16


def words():
    """The instruction words to look at."""
    rng = random.Random(SEED)

    def instruction(opcode, funct3, funct7):
        rd, rs1, rs2 = (rng.randrange(32) for _ in range(3))
        return opcode | rd << 7 | funct3 << 12 | rs1 << 15 | rs2 << 20 | funct7 << 25

    result = [RET_WORD]
    # every funct3 and funct7 for the covered opcodes and for `jalr`
    for opcode in (0x13, 0x33, 0x37, 0x67):
        for funct3 in range(8):
            result += [instruction(opcode, funct3, funct7) for funct7 in range(128)]
    # ordinary instructions, many of each
    for opcode in (0x13, 0x33):
        for funct3 in range(8):
            for funct7 in (0, 0x20):
                result += [instruction(opcode, funct3, funct7) for _ in range(300)]
    result += [0x37 | rng.getrandbits(25) << 7 for _ in range(300)]
    # one bit away from an ordinary instruction
    for word in (0x00B50533, 0x40628533, 0x00151513, 0x41F55513, 0xFFF50513, 0x12345537, RET_WORD):
        result += [word ^ (1 << bit) for bit in range(32)]
    result += [rng.getrandbits(32) for _ in range(WORDS - len(result))]
    # Keep the original cases first so the execution recordings stay the same.
    for funct3 in (0, 1, 4, 5, 6, 7):
        sample = [0x63 | funct3 << 12 | rng.getrandbits(25) << 7 & ~0x707f for _ in range(200)]
        result += sample
        result += [sample[0] ^ (1 << bit) for bit in range(32)]
    sample = [0x6f | rng.getrandbits(20) << 12 for _ in range(200)]
    result += sample
    result += [sample[0] ^ (1 << bit) for bit in range(32)]
    # All funct3 values, including RV64 and reserved neighbors. Vary every offset bit.
    for opcode in (0x03, 0x23):
        for funct3 in range(8):
            for i in range(200):
                offset = (1 << (i - 1)) if 1 <= i <= 12 else rng.randrange(4096)
                r1, r2 = rng.randrange(32), rng.randrange(32)
                if opcode == 0x03:
                    word = opcode | r2 << 7 | funct3 << 12 | r1 << 15 | offset << 20
                else:
                    word = opcode | (offset & 31) << 7 | funct3 << 12 | r1 << 15 | r2 << 20 | (offset >> 5) << 25
                result.append(word)
    return result + multiply_and_divide_words()


def multiply_and_divide_words():
    """200 words for each instruction of the M extension, and the words one bit away from two of them."""
    rng = random.Random(SEED + 3)
    result = [0x02000033 | funct3 << 12 | rng.getrandbits(5) << 7 | rng.getrandbits(10) << 15
              for funct3 in range(8) for _ in range(200)]
    for word in (0x02B50533, 0x02B54533):  # mul a0, a0, a1 and div a0, a0, a1
        result += [word ^ (1 << bit) for bit in range(32)]
    return result


def disassemble(all_words, folder):
    """What objdump calls each word: its name and its operands."""
    code = folder / "words.bin"
    # 64 zero bytes after each word, enough padding for even long instruction prefixes
    code.write_bytes(b"".join(struct.pack("<I", w) + bytes(64) for w in all_words))
    options = ["-D", "-z", "-b", "binary", "-m", "riscv:rv32", "-M", "no-aliases,numeric"]
    text = output(["riscv64-elf-objdump", *options, str(code)])
    names = [("", "")] * len(all_words)
    for line in text.splitlines():
        found = re.match(r"\s*([0-9a-f]+):\s+[0-9a-f]+\s+([.\w]+)\s*([^#]*)", line)
        if found and int(found[1], 16) % 68 == 0:
            names[int(found[1], 16) // 68] = (found[2], found[3].strip())
    return names


def number(operand):
    return int(operand.removeprefix("x"), 16 if "0x" in operand else 10)


def decode(all_words, folder):
    """The lines of decode.txt: word, kind, operation, rd, rs1, and rs2 or the constant."""
    lines = []
    for index, (word, (name, operands)) in enumerate(zip(all_words, disassemble(all_words, folder))):
        line = [word, UNCOVERED, 0, 0, 0, 0]
        if name in OPERATIONS:
            line = [word, REGISTER, OPERATIONS.index(name), *map(number, operands.split(","))]
        elif name in WITH_CONSTANT:
            rd, rs1, constant = map(number, operands.split(","))
            # objdump also prints shifts by 32 and more, which only 64-bit processors have
            if name not in ("slli", "srli", "srai") or constant < 32:
                operation = OPERATIONS.index(WITH_CONSTANT[name])
                line = [word, CONSTANT, operation, rd, rs1, constant % 2**32]
        elif name in LOADS or name in STORES:
            match = re.fullmatch(r"x(\d+),\s*(-?(?:0x[0-9a-f]+|\d+))\(x(\d+)\)", operands)
            if not match:
                sys.exit(f"unreadable memory operand: {name} {operands}")
            reg, offset, base = int(match[1]), int(match[2], 0), int(match[3])
            kind = LOAD if name in LOADS else STORE
            op = (LOADS if kind == LOAD else STORES).index(name)
            line = [word, kind, op, reg, base, offset % 2**32]
        elif name == "lui":
            rd, constant = map(number, operands.split(","))
            line = [word, LUI, 0, rd, 0, constant << 12]
        elif name in BRANCHES:
            rs1, rs2, destination = map(number, operands.split(","))
            offset = (destination - index * 68) % 2**32
            line = [word, BRANCH, BRANCHES.index(name), 0, rs1, rs2 | offset << 5]
        elif name == "jal":
            rd, destination = map(number, operands.split(","))
            if rd == 0:
                line = [word, JUMP, 0, 0, 0, (destination - index * 68) % 2**32]
        elif word == RET_WORD:
            line = [word, RET, 0, 0, 0, 0]
        lines.append(line)
    return lines


def expansion(name, operands, address):
    """The instruction of decode.txt that a 16-bit one stands for, in the words of the manual."""
    registers = {"c.sub": "sub", "c.xor": "xor", "c.or": "or", "c.and": "and", "c.add": "add"}
    constants = {"c.addi": "add", "c.addi16sp": "add", "c.andi": "and",
                 "c.slli": "sll", "c.srli": "srl", "c.srai": "sra"}
    if name in ("c.lw", "c.lwsp", "c.sw", "c.swsp"):
        reg, offset, base = map(number, re.fullmatch(r"(x\d+),(\d+)\((x\d+)\)", operands).groups())
        kind, names = (LOAD, LOADS) if name.startswith("c.l") else (STORE, STORES)
        return [kind, names.index(name[2:4]), reg, base, offset]
    if name not in (*registers, *constants, "c.mv", "c.li", "c.addi4spn", "c.lui", "c.beqz", "c.bnez", "c.j", "c.jr"):
        return None
    values = [number(operand) for operand in operands.split(",")]
    if name in registers:
        rd, rs2 = values
        return [REGISTER, OPERATIONS.index(registers[name]), rd, rd, rs2]
    if name == "c.mv":
        return [REGISTER, OPERATIONS.index("add"), values[0], 0, values[1]]
    if name in constants:
        rd, constant = values
        # objdump also prints what is only for 64-bit processors, and an addition of 0 that is reserved
        if name in ("c.slli", "c.srli", "c.srai") and constant >= 32 or (name, constant) == ("c.addi16sp", 0):
            return None
        return [CONSTANT, OPERATIONS.index(constants[name]), rd, rd, constant % 2**32]
    if name == "c.li":
        return [CONSTANT, OPERATIONS.index("add"), values[0], 0, values[1] % 2**32]
    if name == "c.addi4spn":
        return [CONSTANT, OPERATIONS.index("add"), *values]
    if name == "c.lui":
        return [LUI, 0, values[0], 0, (values[1] << 12) % 2**32]
    if name in ("c.beqz", "c.bnez"):
        offset = (values[1] - address) % 2**32
        return [BRANCH, BRANCHES.index(name[2:5]), 0, values[0], offset << 5]
    if name == "c.j":
        return [JUMP, 0, 0, 0, (values[0] - address) % 2**32]
    if (name, values) == ("c.jr", [1]):
        return [RET, 0, 0, 0, 0]
    return None


def halves(folder):
    """The lines of halves.txt: every halfword that is covered. All others have to be refused."""
    lines = []
    for half, (name, operands) in enumerate(disassemble(range(2**16), folder)):
        if not name:
            sys.exit(f"objdump says nothing about {half:04x}")
        # the others are the lower halves of longer instructions
        if half % 4 != 3:
            meaning = expansion(name, operands, half * 68)
            if meaning:
                lines.append([half, *meaning])
    check_expansion(lines, folder)
    return lines


def check_expansion(lines, folder):
    """Has the assembler shorten the 32-bit instruction in each line. It has to give the same halfword,
    or one that is read as the same instruction: `addi x2,x2,16` fits into two forms.

    Left out is what changes no register, because the assembler has other ways to write that."""
    names = {REGISTER: OPERATIONS, LOAD: LOADS, STORE: STORES, BRANCH: BRANCHES}
    meanings = {half: meaning for half, *meaning in lines}
    text, expected = [], []
    for half, kind, op, rd, rs1, last in lines:
        nothing = kind in (REGISTER, CONSTANT, LUI) and rd == 0
        if nothing or kind == CONSTANT and last == 0 and rd == rs1 and OPERATIONS[op] != "and":
            continue
        expected.append(half)
        name = names[kind][op] if kind in names else OPERATIONS[op] + "i"
        signed = (last ^ 2**31) - 2**31
        text.append({
            REGISTER: f"{name} x{rd}, x{rs1}, x{last}",
            CONSTANT: f"{name} x{rd}, x{rs1}, {signed}",
            LUI: f"lui x{rd}, {last >> 12}",
            RET: "ret",
            BRANCH: f"{name} x{rs1}, x{last % 32}, .+{((last >> 5) ^ 2**31) - 2**31}",
            JUMP: f"j .+{signed}",
            LOAD: f"{name} x{rd}, {last}(x{rs1})",
            STORE: f"{name} x{rd}, {last}(x{rs1})",
        }[kind])
    source, code, binary = folder / "halves.S", folder / "halves.o", folder / "halves.bin"
    # far enough apart that every branch stays within the file
    source.write_text(".org 4096\n" + "\n.balign 4\n".join(text) + "\n.balign 4\n.space 4096\n")
    output(["riscv64-elf-as", "-march=rv32ic", "-mno-relax", str(source), "-o", str(code)])
    output(["riscv64-elf-objcopy", "-O", "binary", "-j", ".text", str(code), str(binary)])
    content = binary.read_bytes()[4096:]
    for i, half in enumerate(expected):
        result = int.from_bytes(content[4 * i:4 * i + 2], "little")
        if meanings.get(result) != meanings[half]:
            sys.exit(f"{half:04x} was read as '{text[i]}', and the assembler makes {result:04x} of that")
    if len(content) != 4 * len(expected) + 4096:
        sys.exit("the assembler made code of an unexpected size")


def cases(decoded):
    """The instructions to run: word, kind, rd, rs1, rs2 and the two inputs."""
    rng = random.Random(SEED + 1)
    corners = [0, 1, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 31, 32, 33]
    by_operation = {}
    for line in decoded:
        if line[1] in (REGISTER, CONSTANT, LUI) and line[2] < FIRST_M:
            by_operation.setdefault((line[1], line[2]), []).append(line)
    result = []
    for _, lines in sorted(by_operation.items()):
        for i in range(RUNS_PER_OPERATION):
            word, kind, _, _, rs1, rs2 = lines[i % len(lines)]
            # x0, equal registers and overwritten inputs come up often enough only on purpose
            if kind != LUI:
                rs1 = 0 if i % 4 == 0 else rng.randrange(1, 32)
                word = word & ~(31 << 15) | rs1 << 15
            if kind == REGISTER:
                rs2 = [rng.randrange(1, 32), 0, rs1, rng.randrange(1, 32)][i % 4]
                word = word & ~(31 << 20) | rs2 << 20
            rd = [0, rs1, rs2 if kind == REGISTER else rs1, rng.randrange(32)][i // 4 % 4]
            word = word & ~(31 << 7) | rd << 7
            x, y = corners[i % 8], corners[i // 8 % 8]
            if i >= 64:
                x, y = rng.getrandbits(32), rng.getrandbits(32)
            result.append((word, kind, rd, rs1, rs2, x, y))
    result += [(RET_WORD, RET, 0, 1, 0, 0, 0)] * RUNS_PER_OPERATION
    return result + multiply_and_divide_cases(decoded) + edge_cases(decoded)


def multiply_and_divide_cases(decoded):
    """The same for the M extension. They have their own random numbers, so the cases above stay as they are."""
    rng = random.Random(SEED + 4)
    # every pair of these, which includes divisions by zero and the smallest number divided by -1
    corners = [0, 1, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 2, 7, 0xFFFFFFF9]
    result = []
    for operation in range(FIRST_M, len(OPERATIONS)):
        lines = [line for line in decoded if line[1:3] == [REGISTER, operation]]
        for i in range(RUNS_PER_OPERATION):
            rd, rs1, rs2 = rng.sample(range(1, 32), 3)
            if i < 64:
                x, y = corners[i // 8], corners[i % 8]
                rd = [rd, rs1, rs2][i % 3]
            else:
                # big and small numbers of both signs, because big ones alone have hardly any quotients
                x, y = ((rng.getrandbits(32) >> rng.randrange(32)) * rng.choice([1, -1]) % 2**32 for _ in range(2))
                rd, rs1, rs2 = [(rd, rs1, rs2), (rs1, rs1, rs2), (rs2, rs1, rs2), (rd, rs1, rs1),
                                (0, rs1, rs2), (rd, 0, rs2), (rd, rs1, 0), (rs1, rs1, rs1)][i % 8]
                if rs1 == rs2:
                    x = y
            word = lines[i % len(lines)][0] & 0xFE00707F | rd << 7 | rs1 << 15 | rs2 << 20
            result.append((word, REGISTER, rd, rs1, rs2, x, y))
    return result


def edge_cases(decoded):
    """Every pair of small and extreme numbers for each operation, and the constants at both ends of their range.

    The registers are three different ones and never x0, so that every result can be seen."""
    rng = random.Random(SEED + 6)
    edges = [0, 1, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF]
    first = {}
    for word, kind, operation, *_ in decoded:
        if kind in (REGISTER, CONSTANT, LUI) and operation < FIRST_M:
            first.setdefault((kind, operation), word)
    runs = []
    for (kind, operation), word in sorted(first.items()):
        if kind == REGISTER:
            values = [*edges, 31, 32, 33]
            runs += [(kind, word & 0xFE00707F, x, y) for x in values for y in values]
        elif kind == LUI:
            runs += [(kind, word & 0x7F | constant << 12, 0, 0) for constant in (0, 1, 0x7FFFF, 0x80000, 0xFFFFF)]
        elif OPERATIONS[operation] in ("sll", "srl", "sra"):
            runs += [(kind, word & 0xFE00707F | amount << 20, x, 0) for amount in (0, 1, 31) for x in edges]
        else:
            for constant in (0, 1, -1, 2047, -2048):
                near = [n % 2**32 for n in (constant - 1, constant, constant + 1)]
                runs += [(kind, word & 0x707F | constant % 2**12 << 20, x, 0) for x in sorted({*edges, *near})]
    result = []
    for kind, word, x, y in runs:
        rd, rs1, rs2 = rng.sample(range(1, 32), 3)
        if kind == LUI:
            rs1 = 0
        if kind == REGISTER:
            word |= rs2 << 20
        result.append((word | rd << 7 | rs1 << 15, kind, rd, rs1, rs2, x, y))
    return result


def branch_word(funct3, rs1, rs2, offset):
    """Encode a 32-bit branch or a jump without a link register."""
    if funct3 is None:
        imm = offset & 0x1fffff
        word = 0x6f | ((imm >> 20) & 1) << 31 | ((imm >> 1) & 0x3ff) << 21
        return word | ((imm >> 11) & 1) << 20 | ((imm >> 12) & 0xff) << 12
    imm = offset & 0x1fff
    word = 0x63 | funct3 << 12 | rs1 << 15 | rs2 << 20
    return word | ((imm >> 12) & 1) << 31 | ((imm >> 5) & 0x3f) << 25 | ((imm >> 1) & 0xf) << 8 | ((imm >> 11) & 1) << 7


def branch_cases():
    """Independent fixed-seed branch cases: word, source registers, and input values."""
    rng = random.Random(SEED + 2)
    corners = [0, 1, 0xffffffff, 0x80000000, 0x7fffffff]
    result = []
    for funct3 in (0, 1, 4, 5, 6, 7, None):
        for i in range(256):
            if i < 25:
                x, y = corners[i // 5], corners[i % 5]
            elif i < 50:
                x = corners[(i - 25) // 5]
                y = x ^ (1 << ((i - 25) % 5))
            elif i % 4 == 0:
                x = y = rng.getrandbits(32)
            else:
                x, y = rng.getrandbits(32), rng.getrandbits(32)
            rs1, rs2 = rng.randrange(1, 32), rng.randrange(1, 32)
            if i < 25:
                rs1, rs2 = 10, 11
            elif i % 12 == 0:
                rs1 = 0
            elif i % 12 == 1:
                rs2 = 0
            elif i % 12 == 2:
                rs2 = rs1
            if funct3 in (0, 1) and i >= 50 and i % 2 == 0:
                if rs1 == 0 or rs2 == 0:
                    x = y = 0
                else:
                    y = x
            if rs1 == rs2:
                y = x
            offset = [-4096, 4092, -16, -8, 8, 12, 16, 24][i % 8]
            if funct3 is None:
                rs1 = rs2 = 0
            word = branch_word(funct3, rs1, rs2, offset)
            result.append((word, rs1, rs2, x, y, offset))
    return result

def program(all_cases):
    """Assembly that runs every case, stores all registers after each, and sends them out."""
    lines = [".option norvc", ".globl _start", "_start:"]
    for i, (word, kind, _, rs1, rs2, x, y) in enumerate(all_cases):
        start = [0] * 32
        start[rs1] = x
        if kind == REGISTER:
            start[rs2] = y
        lines += [f"li x{r}, {start[r]}" for r in range(1, 32)]
        if kind == RET:
            lines += [f"la x1, after{i}", f".word {word}", "j wrong", f"after{i}:"]
        else:
            lines += [f".word {word}"]
        lines += ["csrw mscratch, x31", f"li x31, {RESULTS + i * BLOCK}"]
        lines += [f"sw x{r}, {r * 4}(x31)" for r in range(31)]
        lines += ["csrr x30, mscratch", "sw x30, 124(x31)"]
    lines += [f"li x5, {RESULTS}", f"li x6, {len(all_cases) * BLOCK}", f"li x7, {SERIAL_PORT}"]
    lines += ["1: lbu x8, 0(x5)", "sb x8, 0(x7)", "addi x5, x5, 1", "addi x6, x6, -1"]
    lines += ["bnez x6, 1b", f"wrong: li x5, {POWER_OFF}", "li x6, 0x5555", "sw x6, 0(x5)"]
    return "\n".join([*lines, "2: j 2b", ""])


def execute(all_cases, folder):
    """The lines of execute.txt: word, both inputs, and the destination register afterwards."""
    source, binary = folder / "cases.S", folder / "cases.elf"
    source.write_text(program(all_cases))
    options = ["-march=rv32i_zicsr", "-mabi=ilp32", "-nostdlib", "-nostartfiles"]
    options += [f"-Wl,-Ttext={RAM:#x}", "-Wl,--no-relax"]
    output(["riscv64-elf-gcc", *options, str(source), "-o", str(binary)])
    machine = ["-M", "virt", "-bios", "none", "-nographic", "-monitor", "none", "-serial", "stdio"]
    run = ["qemu-system-riscv32", *machine, "-kernel", str(binary)]
    sent = subprocess.run(run, check=True, capture_output=True, timeout=120).stdout
    if len(sent) != len(all_cases) * BLOCK:
        sys.exit(f"QEMU sent {len(sent)} bytes instead of {len(all_cases) * BLOCK}")
    lines = []
    for i, (word, kind, rd, rs1, rs2, x, y) in enumerate(all_cases):
        after = struct.unpack_from("<32I", sent, i * BLOCK)
        if kind == RET:
            x = after[1]  # the address to return to, which only the linker knows
        expected = [0] * 32
        expected[rs1] = x
        if kind == REGISTER:
            expected[rs2] = y
        expected[0] = 0
        for r in range(32):
            if r != rd and after[r] != expected[r]:
                sys.exit(f"{word:08x} changed x{r}, which it does not name as its destination")
        lines.append([word, x, y, after[rd]])
    return lines


# What one run of a halfword leaves in memory: 32 registers, how far the code got, and why it stopped.
HALF_BLOCK = 34 * 4
# The 16-bit calculations by objdump's names, and how many of the covered halfwords have each name.
HALF_NAMES = {
    "c.addi4spn": 2040, "c.addi": 2048, "c.li": 2048, "c.addi16sp": 63, "c.lui": 1953,
    "c.srli": 256, "c.srai": 256, "c.andi": 512, "c.sub": 64, "c.xor": 64,
    "c.or": 64, "c.and": 64, "c.slli": 1024, "c.mv": 992, "c.add": 992,
}


def signed(n):
    """The signed number that these 32 bits stand for."""
    return (n ^ 2**31) - 2**31


def choose_half_lines(name, lines, features, rng):
    """Choose 160 lines covering all available features."""
    available = [(line, features(line)) for line in lines]
    needed = set().union(*(f for _, f in available))
    selected = []
    rng.shuffle(available)
    while needed:
        line, covered = max(available, key=lambda item: len(item[1] & needed))
        if not covered & needed:
            sys.exit(f"{name}: missing coverage {needed}")
        selected.append(line)
        needed -= covered
        available.remove((line, covered))
    if len(selected) > 160:
        sys.exit(f"{name}: coverage needs more than 160 runs")
    selected += [rng.choice(lines) for _ in range(160 - len(selected))]
    return selected


def half_cases(folder):
    """Choose runs covering each form's registers, constants and hints."""
    rng = random.Random(SEED + 5)
    names = disassemble(range(2**16), folder)
    groups = {name: [] for name in HALF_NAMES}
    for line in halves(folder):
        name = names[line[0]][0]
        if name in groups:
            groups[name].append(line)
    corners = [0, 1, 0xffffffff, 0x80000000, 0x7fffffff, 31, 32, 33]
    result = []
    for name, lines in groups.items():
        if len(lines) != HALF_NAMES[name]:
            sys.exit(f"{name}: expected {HALF_NAMES[name]} halfwords, got {len(lines)}")
        constants = [line[5] for line in lines if line[1] in (CONSTANT, LUI)]
        low = min(constants, key=signed, default=None)
        high = max(constants, key=signed, default=None)

        def features(line):
            _, kind, _, rd, rs1, last = line
            found = {("rd", rd), ("rs1", rs1)}
            if kind == REGISTER:
                found.add(("rs2", last))
            else:
                found |= {("bit", bit, (last >> bit) & 1) for bit in range(32)}
                if last == low:
                    found.add(("minimum",))
                if last == high:
                    found.add(("maximum",))
                if last == 0:
                    found.add(("zero",))
            return found

        selected = choose_half_lines(name, lines, features, rng)
        for i, (half, kind, _, rd, rs1, last) in enumerate(selected):
            rs2 = last if kind == REGISTER else 0
            x, y = (corners[i % 8], corners[i // 8 % 8]) if i < 64 else (rng.getrandbits(32), rng.getrandbits(32))
            if rs1 == rs2:
                y = x
            result.append((half, rd, rs1, rs2, x, y))
    return result


def half_program(all_cases):
    """Run each halfword and save registers and the breakpoint exception."""
    lines = [".option norvc", ".option norelax", ".globl _start", "_start:"]
    for i, (half, rd, rs1, rs2, x, y) in enumerate(all_cases):
        start = [0] * 32
        start[rs1] = x
        start[rs2] = y
        lines += [f"la x31, after{i}", "csrw mtvec, x31"]
        lines += [f"li x{r}, {start[r]}" for r in range(1, 32)]
        lines += [f"half{i}: .2byte {half}", ".2byte 0x9002", f"after{i}:"]
        lines += ["csrw mscratch, x31", f"li x31, {RESULTS + i * HALF_BLOCK}"]
        lines += [f"sw x{r}, {r * 4}(x31)" for r in range(31)]
        lines += ["csrr x30, mscratch", "sw x30, 124(x31)"]
        lines += ["csrr x30, mepc", f"la x29, half{i}", "sub x30, x30, x29", "sw x30, 128(x31)"]
        lines += ["csrr x30, mcause", "sw x30, 132(x31)"]
    lines += [f"li x5, {RESULTS}", f"li x6, {len(all_cases) * HALF_BLOCK}", f"li x7, {SERIAL_PORT}"]
    lines += ["1: lbu x8, 0(x5)", "sb x8, 0(x7)", "addi x5, x5, 1", "addi x6, x6, -1", "bnez x6, 1b"]
    lines += [f"li x5, {POWER_OFF}", "li x6, 0x5555", "sw x6, 0(x5)", "2: j 2b", ""]
    return "\n".join(lines)


def execute_halves(all_cases, folder):
    """Record each result and reject unexpected register changes or exceptions."""
    source, binary = folder / "half-runs.S", folder / "half-runs.elf"
    source.write_text(half_program(all_cases))
    output(["riscv64-elf-gcc", "-march=rv32imc_zicsr", "-mabi=ilp32", "-nostdlib", "-nostartfiles",
            f"-Wl,-Ttext={RAM:#x}", "-Wl,--no-relax", str(source), "-o", str(binary)])
    machine = ["-M", "virt", "-bios", "none", "-nographic", "-monitor", "none", "-serial", "stdio"]
    sent = subprocess.run(["qemu-system-riscv32", *machine, "-kernel", str(binary)],
                          check=True, capture_output=True, timeout=120).stdout
    if len(sent) != len(all_cases) * HALF_BLOCK:
        sys.exit(f"QEMU sent {len(sent)} bytes instead of {len(all_cases) * HALF_BLOCK}")
    lines = []
    for i, (half, rd, rs1, rs2, x, y) in enumerate(all_cases):
        after = struct.unpack_from("<34I", sent, i * HALF_BLOCK)
        expected = [0] * 32
        expected[rs1], expected[rs2] = x, y
        expected[0] = 0
        if after[32:] != (2, 3):
            sys.exit(f"{half:04x}: unexpected exception distance and cause {after[32:]}")
        for r in range(32):
            if r != rd and after[r] != expected[r]:
                sys.exit(f"{half:04x} changed x{r}, which it does not name as its destination")
        lines.append([half, x, y, after[rd], after[32]])
    return lines


def record_half_runs():
    """The compressed calculation runs and their tool versions."""
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        executed = execute_halves(half_cases(folder), folder)
        memory = execute_half_memory(half_memory_cases(folder), folder)
        branches = execute_half_branches(half_branch_cases(folder), folder)
    return {"halves-execute.txt": text(executed), "halves-memory.txt": text(memory),
            "halves-branches.txt": text(branches),
            "halves-versions.txt": "\n".join([*tool_versions(), ""])}



def half_memory_cases(folder):
    """Choose compressed loads and stores covering registers and offset bits."""
    rng = random.Random(SEED + 6)
    names = disassemble(range(2**16), folder)
    counts = {"c.lw": 2048, "c.sw": 2048, "c.lwsp": 1984, "c.swsp": 2048}
    groups = {name: [] for name in counts}
    for line in halves(folder):
        name = names[line[0]][0]
        if name in groups and line[1] in (LOAD, STORE):
            groups[name].append(line)
    patterns = [0, 0xffffffff, 0x80808080, 0x7f7f7f7f, 0x80007fff, 0x7fff8000, 0x00ff00ff, 0xff00ff00]
    result = []
    for name, lines in groups.items():
        if len(lines) != counts[name]:
            sys.exit(f"{name}: expected {counts[name]} halfwords, got {len(lines)}")
        offsets = {line[5] for line in lines}
        def features(line):
            _, _, _, reg, base, offset = line
            found = {("reg", reg), ("base", base), ("offset", offset) if offset in (min(offsets), max(offsets))
                     or offset and offset & (offset - 1) == 0 else ("ordinary",)}
            found |= {("bit", bit, offset >> bit & 1) for bit in range(8)}
            if reg == base:
                found.add(("same",))
            return found
        selected = choose_half_lines(name, lines, features, rng)
        chosen = set().union(*(features(line) for line in selected))
        limit = 124 if name in ("c.lw", "c.sw") else 252
        required = {("offset", 0), ("offset", limit)}
        required |= {("offset", 1 << bit) for bit in range(2, limit.bit_length())}
        required |= {("bit", bit, value) for bit in range(2, limit.bit_length()) for value in (0, 1)}
        if name in ("c.lw", "c.sw"):
            required.add(("same",))
        if name == "c.swsp":
            required |= {("reg", 0), ("reg", 2)}
        if not required <= chosen:
            sys.exit(f"{name}: missing coverage {required - chosen}")
        for i, (half, kind, _, reg, rs1, offset) in enumerate(selected):
            store = kind == STORE
            window = WINDOWS + 4 * rng.randrange(1024)
            k = rng.choice([4, 8])
            base = window + k - offset
            before = bytearray(rng.randbytes(WINDOW))
            value = rng.getrandbits(32) if store else 0
            if i < len(patterns):
                if store:
                    value = patterns[i]
                else:
                    before[k:k + 4] = struct.pack("<I", patterns[i])
            if store and reg == 0:
                value = 0
            elif store and reg == rs1:
                value = base
            result.append((half, store, reg, rs1, base, value, window, bytes(before)))
    return result


def half_memory_program(all_cases):
    """Run compressed memory instructions and save registers, exception and memory."""
    block = HALF_BLOCK + WINDOW
    lines = [".option norvc", ".option norelax", ".globl _start", "_start:"]
    for i, (half, store, reg, rs1, base, value, window, before) in enumerate(all_cases):
        lines += [f"li x31, {window}"]
        for j, part in enumerate(struct.unpack("<4I", before)):
            lines += [f"li x30, {part}", f"sw x30, {j * 4}(x31)"]
        lines += [f"la x31, after{i}", "csrw mtvec, x31"]
        start = memory_start(rs1, reg, store, base, value)
        lines += [f"li x{r}, {start[r]}" for r in range(1, 32)]
        lines += [f"half{i}: .2byte {half}", ".2byte 0x9002", f"after{i}:"]
        lines += ["csrw mscratch, x31", f"li x31, {RESULTS + i * block}"]
        lines += [f"sw x{r}, {r * 4}(x31)" for r in range(31)]
        lines += ["csrr x30, mscratch", "sw x30, 124(x31)", "csrr x30, mepc", f"la x29, half{i}",
                  "sub x30, x30, x29", "sw x30, 128(x31)", "csrr x30, mcause", "sw x30, 132(x31)",
                  f"li x30, {window}"]
        for j in range(4):
            lines += [f"lw x29, {j * 4}(x30)", f"sw x29, {HALF_BLOCK + j * 4}(x31)"]
    lines += [f"li x5, {RESULTS}", f"li x6, {len(all_cases) * block}", f"li x7, {SERIAL_PORT}",
              "1: lbu x8, 0(x5)", "sb x8, 0(x7)", "addi x5, x5, 1", "addi x6, x6, -1",
              "bnez x6, 1b", f"li x5, {POWER_OFF}", "li x6, 0x5555", "sw x6, 0(x5)", "2: j 2b", ""]
    return "\n".join(lines)


def execute_half_memory(all_cases, folder):
    """Record compressed memory runs and reject unexpected exceptions or register changes."""
    source, binary = folder / "half-memory.S", folder / "half-memory.elf"
    source.write_text(half_memory_program(all_cases))
    output(["riscv64-elf-gcc", "-march=rv32imc_zicsr", "-mabi=ilp32", "-nostdlib", "-nostartfiles",
            f"-Wl,-Ttext={RAM:#x}", "-Wl,--no-relax", str(source), "-o", str(binary)])
    machine = ["-M", "virt", "-bios", "none", "-nographic", "-monitor", "none", "-serial", "stdio"]
    sent = subprocess.run(["qemu-system-riscv32", *machine, "-kernel", str(binary)],
                          check=True, capture_output=True, timeout=120).stdout
    block = HALF_BLOCK + WINDOW
    if len(sent) != len(all_cases) * block:
        sys.exit(f"QEMU sent {len(sent)} bytes instead of {len(all_cases) * block}")
    lines = []
    for i, (half, store, reg, rs1, base, value, window, before) in enumerate(all_cases):
        after = struct.unpack_from("<34I", sent, i * block)
        if after[32:] != (2, 3):
            sys.exit(f"{half:04x}: unexpected exception distance and cause {after[32:]}")
        expected = memory_start(rs1, reg, store, base, value)
        for r in range(32):
            if (store or r != reg) and after[r] != expected[r]:
                sys.exit(f"{half:04x} unexpectedly changed x{r}")
        memory = sent[i * block + HALF_BLOCK:(i + 1) * block]
        lines.append([half, window, base, value, int.from_bytes(before, "little"),
                      int.from_bytes(memory, "little"), 0 if store else after[reg], after[32]])
    return lines



def half_branch_cases(folder):
    """Choose mixed-width pieces and branch inputs with both outcomes and directions."""
    rng = random.Random(SEED + 7)
    lookup = {}
    for half, kind, op, _, rs1, last in halves(folder):
        if kind == BRANCH and op in (0, 1):
            lookup[(op, rs1, last >> 5)] = half
        elif kind == JUMP:
            lookup[(None, 0, last)] = half
    result = []
    kinds = ['c.beqz', 'c.bnez', 'c.j', 0, 1, 4, 5, 6, 7, None]
    corners = [0, 1, 0xffffffff, 0x80000000, 0x7fffffff]
    for kind in kinds:
        for i in range(96):
            length = rng.randrange(8, 25)
            index = rng.randrange(3, length - 3)
            forward = i % 2 == 0
            target = rng.randrange(index + 2, length) if forward else rng.randrange(index - 1)
            code = [rng.choice([0x9002, 0x00100073]) for _ in range(length)]
            code[index - 1], code[index + 1] = 0x9002, 0x00100073
            size = 2 if isinstance(kind, str) else 4
            sizes = [2 if word == 0x9002 else 4 for word in code]
            sizes[index] = size
            starts = [sum(sizes[:n]) for n in range(length)]
            offset = starts[target] - starts[index]
            compressed = isinstance(kind, str)
            jump = kind in ('c.j', None)
            rs1 = (8 + i % 8) if compressed and not jump else (0 if jump else rng.randrange(1, 32))
            rs2 = 0 if compressed or jump else rng.randrange(1, 32)
            if not compressed and not jump and rs1 == rs2:
                rs2 = rs1 % 31 + 1
            want = (i // 2) % 2 == 0
            if not compressed and not jump:
                if i % 12 == 0:
                    rs1 = 0
                elif i % 12 == 1 and not (kind == 6 and want or kind == 7 and not want):
                    rs2 = 0
                elif i % 12 in (2, 3) and want == (kind in (0, 5, 7)):
                    rs2 = rs1
            if jump:
                x = y = 0
            elif compressed:
                x = 0 if want == (kind == 'c.beqz') else rng.choice(corners[1:])
                y = 0
            else:
                attempts = 0
                while True:
                    attempts += 1
                    if attempts > 10000:
                        sys.exit(f"cannot choose inputs for {kind}, case {i}")
                    x, y = ((rng.choice(corners), rng.choice(corners)) if i < 40
                            else (rng.getrandbits(32), rng.getrandbits(32)))
                    if i % 8 == 4 and attempts < 20:
                        y = x ^ (1 << (i % 32))
                    if rs1 == 0:
                        x = 0
                    if rs2 == 0:
                        y = 0
                    if rs1 == 0 and ((kind == 6 and not want) or (kind == 7 and want)):
                        y = 0
                    if rs1 == rs2 or (kind in (0, 1) and want == (kind == 0)):
                        if rs1 == 0:
                            y = 0
                        elif rs2 == 0:
                            x = 0
                        else:
                            y = x
                    sx, sy = signed(x), signed(y)
                    taken = {0: x == y, 1: x != y, 4: sx < sy, 5: sx >= sy, 6: x < y, 7: x >= y}[kind]
                    if taken == want:
                        break
            if compressed:
                op = None if jump else (0 if kind == 'c.beqz' else 1)
                code[index] = lookup[(op, rs1, offset % 2**32)]
            else:
                code[index] = branch_word(kind, rs1, rs2, offset)
            result.append((code, index, rs1, rs2, x, y))
    return result


def half_branch_program(all_cases):
    """Run each mixed-width piece and record the breakpoint and registers."""
    lines = ['.option norvc', '.option norelax', '.globl _start', '_start:']
    for i, (code, index, rs1, rs2, x, y) in enumerate(all_cases):
        start = memory_start(rs1, rs2, True, x, y)
        lines += [f'la x31, after{i}', 'csrw mtvec, x31']
        lines += [f'li x{r}, {start[r]}' for r in range(1, 32)]
        lines += [f'j branch{i}', '.balign 4', f'piece{i}:']
        for j, word in enumerate(code):
            if j == index:
                lines.append(f'branch{i}:')
            lines.append(f'.2byte {word}' if word & 3 != 3 else f'.4byte {word}')
        lines += ['.balign 4', f'after{i}:', 'csrw mscratch, x31', f'li x31, {RESULTS + i * HALF_BLOCK}']
        lines += [f'sw x{r}, {r * 4}(x31)' for r in range(31)]
        lines += ['csrr x30, mscratch', 'sw x30, 124(x31)', 'csrr x30, mepc', f'la x29, piece{i}',
                  'sub x30, x30, x29', 'sw x30, 128(x31)', 'csrr x30, mcause', 'sw x30, 132(x31)']
    lines += [f'li x5, {RESULTS}', f'li x6, {len(all_cases) * HALF_BLOCK}', f'li x7, {SERIAL_PORT}',
              '1: lbu x8, 0(x5)', 'sb x8, 0(x7)', 'addi x5, x5, 1', 'addi x6, x6, -1', 'bnez x6, 1b',
              f'li x5, {POWER_OFF}', 'li x6, 0x5555', 'sw x6, 0(x5)', '2: j 2b', '']
    return '\n'.join(lines)


def execute_half_branches(all_cases, folder):
    """Record branch landing bytes and reject register changes or unexpected traps."""
    source, binary = folder / 'half-branches.S', folder / 'half-branches.elf'
    source.write_text(half_branch_program(all_cases))
    output(['riscv64-elf-gcc', '-march=rv32imc_zicsr', '-mabi=ilp32', '-nostdlib', '-nostartfiles',
            f'-Wl,-Ttext={RAM:#x}', '-Wl,--no-relax', str(source), '-o', str(binary)])
    machine = ['-M', 'virt', '-bios', 'none', '-nographic', '-monitor', 'none', '-serial', 'stdio']
    sent = subprocess.run(['qemu-system-riscv32', *machine, '-kernel', str(binary)],
                          check=True, capture_output=True, timeout=120).stdout
    if len(sent) != len(all_cases) * HALF_BLOCK:
        sys.exit('QEMU sent an unexpected number of bytes for compressed branches')
    lines = []
    for i, (code, index, rs1, rs2, x, y) in enumerate(all_cases):
        after = struct.unpack_from('<34I', sent, i * HALF_BLOCK)
        starts = [sum(2 if word & 3 != 3 else 4 for word in code[:n]) for n in range(len(code))]
        if after[33] != 3 or after[32] not in starts or list(after[:32]) != memory_start(rs1, rs2, True, x, y):
            sys.exit(f'branch case {i} changed registers or trapped at an unexpected address')
        lines.append([index, x, y, after[32], *code])
    return lines


def branch_program(all_cases):
    """Run each branch with distinct landing pads and save every register."""
    block = 33 * 4
    lines = [".option norvc", ".globl _start", "_start:"]
    for i, (word, rs1, rs2, x, y, offset) in enumerate(all_cases):
        start = [0] * 32
        start[rs1] = x
        start[rs2] = y
        lines += [f"li x{r}, {start[r]}" for r in range(1, 32)]
        if offset < 0:
            lines += [f"j branch{i}", f"target{i}:", f"j taken{i}",
                      f".space {-offset - 4}", f"branch{i}:", f".word {word}", f"j nottaken{i}"]
        else:
            lines += [f".word {word}", f"j nottaken{i}", f".space {offset - 8}",
                      f"target{i}:", f"j taken{i}"]
        lines += [f"taken{i}:", "csrwi mtval, 1", f"j save{i}",
                  f"nottaken{i}:", "csrwi mtval, 0", f"save{i}:",
                  "csrw mscratch, x31", f"li x31, {RESULTS + i * block}"]
        lines += [f"sw x{r}, {r * 4}(x31)" for r in range(31)]
        lines += ["csrr x30, mscratch", "sw x30, 124(x31)",
                  "csrr x30, mtval", "sw x30, 128(x31)"]
    lines += [f"li x5, {RESULTS}", f"li x6, {len(all_cases) * block}", f"li x7, {SERIAL_PORT}",
              "1: lbu x8, 0(x5)", "sb x8, 0(x7)", "addi x5, x5, 1", "addi x6, x6, -1",
              "bnez x6, 1b", f"li x5, {POWER_OFF}", "li x6, 0x5555", "sw x6, 0(x5)", "2: j 2b", ""]
    return "\n".join(lines)


def execute_branches(all_cases, folder):
    """Record the observed path, rejecting changes to any register."""
    source, binary = folder / "branches.S", folder / "branches.elf"
    source.write_text(branch_program(all_cases))
    output(["riscv64-elf-gcc", "-march=rv32i_zicsr", "-mabi=ilp32", "-nostdlib", "-nostartfiles",
            f"-Wl,-Ttext={RAM:#x}", "-Wl,--no-relax", str(source), "-o", str(binary)])
    machine = ["-M", "virt", "-bios", "none", "-nographic", "-monitor", "none", "-serial", "stdio"]
    sent = subprocess.run(["qemu-system-riscv32", *machine, "-kernel", str(binary)],
                          check=True, capture_output=True, timeout=120).stdout
    block = 33 * 4
    if len(sent) != len(all_cases) * block:
        sys.exit(f"QEMU sent {len(sent)} bytes instead of {len(all_cases) * block}")
    lines = []
    for i, (word, rs1, rs2, x, y, _) in enumerate(all_cases):
        after = struct.unpack_from("<33I", sent, i * block)
        expected = [0] * 32
        expected[rs1] = x
        expected[rs2] = y
        expected[0] = 0
        if list(after[:32]) != expected or after[32] not in (0, 1):
            sys.exit(f"branch case {i} changed registers or has an invalid path: {after}")
        lines.append([word, x, y, after[32]])
    return lines

def memory_cases():
    """Fixed-seed loads and stores: word, rs1, rs2, rd, base, value, window address, bytes before."""
    rng = random.Random(SEED + 3)
    offsets = [-2048, 2047, -1, 1, 0, -4, 4, -3, 3]
    # bytes with and without the highest bit, in every position of a word
    patterns = [0x00000000, 0xffffffff, 0x80808080, 0x7f7f7f7f, 0x80007fff, 0x7fff8000,
                0x00ff00ff, 0xff00ff00]
    result = []
    for _, opcode, funct3 in MEMORY:
        size = 1 << (funct3 % 4)
        for i in range(MEMORY_RUNS):
            load = opcode == 0x03
            offset = offsets[i] if i < len(offsets) else rng.randrange(-2048, 2048)
            rs1 = rng.randrange(1, 32)
            other = rng.randrange(1, 32)
            # x0 and the base register come up often enough only on purpose
            if i % 8 == 1:
                other = 0
            elif i % 8 == 2:
                other = rs1
            rd, rs2 = (other, 0) if load else (0, other)
            window = WINDOWS + 4 * rng.randrange(1024)
            # where in the window, leaving at least four bytes on each side
            k = rng.randrange(4, WINDOW - 3 - size, size)
            address = window + k
            base = (address - offset) % 2**32
            before = bytearray(rng.randbytes(WINDOW))
            value = 0 if load else rng.getrandbits(32)
            if 16 <= i < 16 + len(patterns):
                pattern = patterns[i - 16]
                if load:
                    before[k:k + size] = struct.pack("<I", pattern)[:size]
                else:
                    value = pattern
            # x0 stores zero, and a register that is also the base stores the address
            if not load and rs2 == 0:
                value = 0
            elif not load and rs2 == rs1:
                value = base
            word = opcode | funct3 << 12 | rs1 << 15
            if load:
                word |= rd << 7 | (offset & 0xfff) << 20
            else:
                word |= rs2 << 20 | (offset & 31) << 7 | (offset >> 5 & 127) << 25
            result.append((word, rs1, rs2, rd, base, value, window, bytes(before)))
    return result


def memory_start(rs1, rs2, store, base, value):
    """The registers before a load or store. `checkMemoryRecord` in Lean makes the same ones."""
    start = [0x5a000000 + r * 0x10101 for r in range(32)]
    if store:
        start[rs2] = value
    start[rs1] = base
    start[0] = 0
    return start


def memory_program(all_cases):
    """Assembly that fills the memory around each address, runs the load or store, and saves all
    registers and that memory."""
    block = BLOCK + WINDOW
    lines = [".option norvc", ".globl _start", "_start:"]
    for i, (word, rs1, rs2, _, base, value, window, before) in enumerate(all_cases):
        lines += [f"li x31, {window}"]
        for j, part in enumerate(struct.unpack("<4I", before)):
            lines += [f"li x30, {part}", f"sw x30, {j * 4}(x31)"]
        start = memory_start(rs1, rs2, word & 127 == 0x23, base, value)
        lines += [f"li x{r}, {start[r]}" for r in range(1, 32)]
        lines += [f".word {word}", "csrw mscratch, x31", f"li x31, {RESULTS + i * block}"]
        lines += [f"sw x{r}, {r * 4}(x31)" for r in range(31)]
        lines += ["csrr x30, mscratch", "sw x30, 124(x31)", f"li x30, {window}"]
        for j in range(4):
            lines += [f"lw x29, {j * 4}(x30)", f"sw x29, {BLOCK + j * 4}(x31)"]
    lines += [f"li x5, {RESULTS}", f"li x6, {len(all_cases) * block}", f"li x7, {SERIAL_PORT}",
              "1: lbu x8, 0(x5)", "sb x8, 0(x7)", "addi x5, x5, 1", "addi x6, x6, -1",
              "bnez x6, 1b", f"li x5, {POWER_OFF}", "li x6, 0x5555", "sw x6, 0(x5)", "2: j 2b", ""]
    return "\n".join(lines)


def execute_memory(all_cases, folder):
    """The lines of memory.txt: word, window address, base, value to store, the 16 bytes before and
    after (the lowest address in the lowest byte), and the destination register afterwards."""
    source, binary = folder / "memory.S", folder / "memory.elf"
    source.write_text(memory_program(all_cases))
    output(["riscv64-elf-gcc", "-march=rv32i_zicsr", "-mabi=ilp32", "-nostdlib", "-nostartfiles",
            f"-Wl,-Ttext={RAM:#x}", "-Wl,--no-relax", str(source), "-o", str(binary)])
    machine = ["-M", "virt", "-bios", "none", "-nographic", "-monitor", "none", "-serial", "stdio"]
    sent = subprocess.run(["qemu-system-riscv32", *machine, "-kernel", str(binary)],
                          check=True, capture_output=True, timeout=120).stdout
    block = BLOCK + WINDOW
    if len(sent) != len(all_cases) * block:
        sys.exit(f"QEMU sent {len(sent)} bytes instead of {len(all_cases) * block}")
    lines = []
    for i, (word, rs1, rs2, rd, base, value, window, before) in enumerate(all_cases):
        after = struct.unpack_from("<32I", sent, i * block)
        expected = memory_start(rs1, rs2, word & 127 == 0x23, base, value)
        for r in range(32):
            if r != rd and after[r] != expected[r]:
                sys.exit(f"{word:08x} changed x{r}, which it does not name as its destination")
        memory = sent[i * block + BLOCK:(i + 1) * block]
        lines.append([word, window, base, value, int.from_bytes(before, "little"),
                      int.from_bytes(memory, "little"), after[rd]])
    return lines


def verify_sail(write=False):
    """Run the recorded cases on the official Sail model and compare all registers."""
    simulator = shutil.which("sail_riscv_sim")
    if not simulator:
        sys.exit("sail_riscv_sim is not installed or not on PATH; see docs/model-check.md")
    decoded = [list(map(int, line.split())) for line in (DATA / "decode.txt").read_text().splitlines()]
    recorded = [list(map(int, line.split())) for line in (DATA / "execute.txt").read_text().splitlines()]
    all_cases = cases(decoded)
    if len(recorded) != len(all_cases):
        sys.exit("recorded cases do not match the generated cases")
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        source, binary = folder / "sail.S", folder / "sail.elf"
        assembly = program(all_cases)
        marker = f"li x5, {RESULTS}\n"
        assembly = assembly.replace(marker, ".globl sail_stop\nsail_stop:\n" + marker, 1)
        source.write_text(assembly)
        output(["riscv64-elf-gcc", "-march=rv32i_zicsr", "-mabi=ilp32", "-nostdlib",
                "-nostartfiles", f"-Wl,-Ttext={RAM:#x},-N,--no-relax", str(source), "-o", str(binary)])
        symbols = output(["riscv64-elf-nm", str(binary)])
        stop = next(line.split()[0] for line in symbols.splitlines() if line.endswith(" sail_stop"))
        run = subprocess.run([simulator, "--rv32", "--trace-mem", "--stop-at-pc", "0x" + stop,
                              str(binary)], capture_output=True, text=True, timeout=300, check=True)
        stores = re.findall(r"mem\[W,0x([0-9a-fA-F]+)\] <- 0x([0-9a-fA-F]+)", run.stdout)
        if len(stores) != 32 * len(all_cases):
            sys.exit(f"Sail produced {len(stores)} register stores, expected {32 * len(all_cases)}")
        differences = []
        sail_records = []
        for i, (case, record) in enumerate(zip(all_cases, recorded)):
            word, kind, rd, rs1, rs2, x, y = case
            if record[:1] != [word] or (kind != RET and record[1:3] != [x, y]):
                sys.exit(f"case {i} does not match execute.txt")
            expected = [0] * 32
            expected[rs1] = record[1]
            if kind == REGISTER:
                expected[rs2] = y
            expected[0] = 0
            expected[rd] = record[3]
            actual_registers = [int(value, 16) for _, value in stores[i * 32:(i + 1) * 32]]
            sail_records.append([word, record[1], y, actual_registers[rd]])
            for reg, (address, value) in enumerate(stores[i * 32:(i + 1) * 32]):
                if int(address, 16) != RESULTS + i * BLOCK + reg * 4:
                    sys.exit(f"unexpected Sail store for case {i}, register {reg}")
                if int(value, 16) != expected[reg]:
                    differences.append((i, reg, expected[reg], int(value, 16)))
        sail_text = "".join(" ".join(map(str, row)) + "\n" for row in sail_records)
        sail_file = DATA / "execute-sail.txt"
        if write and not differences:
            sail_file.write_text(sail_text, encoding="utf-8")
            version_file = DATA / "versions.txt"
            versions = [line for line in version_file.read_text().splitlines()
                        if not line.startswith("Sail RISC-V ")]
            versions.append("Sail RISC-V " + output([simulator, "--version"]).strip())
            version_file.write_text("\n".join(versions) + "\n", encoding="utf-8")
            print("recorded Sail results in execute-sail.txt")
        elif not write and not differences and sail_file.read_text(encoding="utf-8") != sail_text:
            sys.exit("Sail results differ from execute-sail.txt")
        for i, reg, expected, actual in differences[:20]:
            print(f"case {i} x{reg}: recorded {expected:#x}, Sail {actual:#x}")
        print(f"Sail: {len(all_cases)} cases, {len(differences)} register differences")
        return 1 if differences else 0


def output(command):
    return subprocess.run(command, check=True, capture_output=True, encoding="utf-8").stdout


def text(lines):
    return "".join(" ".join(map(str, line)) + "\n" for line in lines)


def tool_versions():
    return [output([tool, "--version"]).splitlines()[0] for tool in TOOLS]


def record_memory():
    """The files for loads and stores. They name their own tool versions, so that they can be
    recorded again without the others."""
    with tempfile.TemporaryDirectory() as name:
        executed = execute_memory(memory_cases(), Path(name))
    return {"memory.txt": text(executed), "memory-versions.txt": "\n".join([*tool_versions(), ""])}


def record_halves():
    """The content of halves.txt. It has to come from the tools that versions.txt names."""
    versions = (DATA / "versions.txt").read_text(encoding="utf-8").splitlines()
    for tool in ("riscv64-elf-objdump", "riscv64-elf-as"):
        version = output([tool, "--version"]).splitlines()[0]
        if version not in versions:
            sys.exit(f"versions.txt does not name {version}; `record` makes all files anew")
    with tempfile.TemporaryDirectory() as name:
        return {"halves.txt": text(halves(Path(name)))}


def record():
    """The content of each file in Tests/data/."""
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        decoded = decode(words(), folder)
        halfwords = halves(folder)
        executed = execute(cases(decoded), folder)
        branch_results = execute_branches(branch_cases(), folder)
    versions = tool_versions()
    version_file = DATA / "versions.txt"
    if version_file.exists():
        versions += [line for line in version_file.read_text().splitlines() if line.startswith("Sail RISC-V ")]

    return {
        "decode.txt": text(decoded),
        "halves.txt": text(halfwords),
        "execute.txt": text(executed),
        "branches.txt": text(branch_results),
        "versions.txt": "\n".join([*versions, ""]),
        **record_memory(),
        **record_half_runs(),
    }


def main():
    parser = argparse.ArgumentParser(description="Records what objdump and QEMU do with RV32IM and its 16-bit forms.")
    parser.add_argument("command", choices=["record", "verify", "record-memory", "verify-memory",
                                            "record-halves", "verify-halves", "record-half-runs", "verify-half-runs",
                                            "record-sail", "verify-sail"])
    command = parser.parse_args().command
    if command in ("record-sail", "verify-sail"):
        return verify_sail(write=command == "record-sail")
    if command.endswith("-memory"):
        files = record_memory()
    elif command.endswith("-half-runs"):
        files = record_half_runs()
    elif command.endswith("-halves"):
        files = record_halves()
    else:
        files = record()
    if command.startswith("record"):
        DATA.mkdir(parents=True, exist_ok=True)
        for name, content in files.items():
            (DATA / name).write_text(content, encoding="utf-8", newline="\n")
        print("recorded " + ", ".join(f"{c.count(chr(10))} lines in {n}" for n, c in files.items()))
        return 0
    changed = [n for n, c in files.items() if (DATA / n).read_text(encoding="utf-8") != c]
    print("differs: " + ", ".join(changed) if changed else "recording again gives the same files")
    return 1 if changed else 0


if __name__ == "__main__":
    sys.exit(main())
