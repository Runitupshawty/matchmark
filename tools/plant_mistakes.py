#!/usr/bin/env python3
"""Build isolated copies of the model with one deliberate error at a time."""
import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODEL = Path('Matchmark/Trusted/RV32.lean')
# Commutative operand swaps, such as swapping the inputs of add, change nothing and are omitted.
MISTAKES = [
    ('memory signed byte', "(v.extractLsb' 0 8).signExtend 32", "(v.extractLsb' 0 8).setWidth 32"),
    ('memory byte order', 'op.extend (readMem s.mem a op.size)',
     'op.extend ((readMem s.mem a op.size >>> 8) ||| (readMem s.mem a op.size <<< 24))'),
    ('memory store offset fields swapped', "(w.extractLsb' 25 7) ++ (w.extractLsb' 7 5)",
     "(w.extractLsb' 7 5) ++ (w.extractLsb' 25 7)"),
    ('memory ignores access size', '(a - g.base).toNat + n ≤ g.size', '(a - g.base).toNat + 1 ≤ g.size'),
    ('memory ignores writable', '(!store || g.writable)', 'true'),
    ('memory ignores address', '(a - g.base).toNat + n ≤ g.size', 'n ≤ g.size'),
    ('memory ignores alignment', 'decide (a.toNat % n = 0) && ', ''),
    ('memory signed half', "(v.extractLsb' 0 16).signExtend 32", "(v.extractLsb' 0 16).setWidth 32"),
    ('memory load ignores offset', 'rd rs1 offset) =>\n    let a := read r rs1 + offset',
     'rd rs1 offset) =>\n    let a := read r rs1'),
    ('memory store ignores offset', 'rs1 rs2 offset) =>\n    let a := read r rs1 + offset',
     'rs1 rs2 offset) =>\n    let a := read r rs1'),
    ('memory store writes hidden x0', '(read r rs2) op.size', '(r rs2) op.size'),
    ('memory store goes down', 'writeMem m (a + 1#32)', 'writeMem m (a - 1#32)'),
    ('memory load needs a writable part', 'allowed parts a op.size false', 'allowed parts a op.size true'),
    ('branch condition eq', '| .eq, a, b => a == b', '| .eq, a, b => a != b'),
    ('branch condition ne', '| .ne, a, b => a != b', '| .ne, a, b => a == b'),
    ('branch condition lt', '| .lt, a, b => a.slt b', '| .lt, a, b => a.ult b'),
    ('branch condition ge', '| .ge, a, b => !a.slt b', '| .ge, a, b => a.slt b'),
    ('branch condition ltu', '| .ltu, a, b => a.ult b', '| .ltu, a, b => a.slt b'),
    ('branch condition geu', '| .geu, a, b => !a.ult b', '| .geu, a, b => a.ult b'),
    ('branch offset piece 1', "((w.extractLsb' 31 1) ++ (w.extractLsb' 7 1)", "((w.extractLsb' 30 1) ++ (w.extractLsb' 7 1)"),
    ('branch offset piece 2', "w.extractLsb' 7 1", "w.extractLsb' 6 1"),
    ('branch offset piece 3', "w.extractLsb' 25 6", "w.extractLsb' 24 6"),
    ('branch offset piece 4', "w.extractLsb' 8 4", "w.extractLsb' 9 4"),
    ('branch offset sign extension', "(w.extractLsb' 25 6) ++ (w.extractLsb' 8 4) ++ 0#1).signExtend 32", "(w.extractLsb' 25 6) ++ (w.extractLsb' 8 4) ++ 0#1).setWidth 32"),
    ('jump offset piece 1', "((w.extractLsb' 31 1) ++ (w.extractLsb' 12 8)", "((w.extractLsb' 30 1) ++ (w.extractLsb' 12 8)"),
    ('jump offset piece 2', "w.extractLsb' 12 8", "w.extractLsb' 11 8"),
    ('jump offset piece 3', "(w.extractLsb' 20 1) ++ (w.extractLsb' 21 10)", "(w.extractLsb' 19 1) ++ (w.extractLsb' 21 10)"),
    ('jump offset piece 4', "w.extractLsb' 21 10", "w.extractLsb' 20 10"),
    ('jump offset sign extension', "(w.extractLsb' 20 1) ++ (w.extractLsb' 21 10) ++ 0#1).signExtend 32", "(w.extractLsb' 20 1) ++ (w.extractLsb' 21 10) ++ 0#1).setWidth 32"),
    ('branch funct3 0', 'funct3 = 0#3 then some Branch.eq', 'funct3 = 2#3 then some Branch.eq'),
    ('branch funct3 1', 'funct3 = 1#3 then some Branch.ne', 'funct3 = 2#3 then some Branch.ne'),
    ('branch funct3 4', 'funct3 = 4#3 then some Branch.lt', 'funct3 = 2#3 then some Branch.lt'),
    ('branch funct3 5', 'funct3 = 5#3 then some Branch.ge', 'funct3 = 2#3 then some Branch.ge'),
    ('branch funct3 6', 'funct3 = 6#3 then some Branch.ltu', 'funct3 = 2#3 then some Branch.ltu'),
    ('branch funct3 7', 'funct3 = 7#3 then some Branch.geu', 'funct3 = 2#3 then some Branch.geu'),
    ('branch opcode', 'opcode = 0x63#7', 'opcode = 0x62#7'),
    ('jump opcode', 'opcode = 0x6f#7', 'opcode = 0x6e#7'),
    ('jump x0', 'opcode = 0x6f#7 ∧ rd = 0#5', 'opcode = 0x6f#7 ∧ rd = 1#5'),
    ('target nonnegative', 'if byte ≥ 0 then startingAt', 'if true then startingAt'),
    ('target in the middle of an instruction', 'if byte < i.size then none', 'if byte < 2 then none'),
    ('target bound', '| [], _ => none', '| [], _ => some 0'),
    ('target counts from the next instruction', 'code.take index', 'code.take (index + 1)'),
    ('halfword counts as four bytes', '| .half _ => 2', '| .half _ => 4'),
    ('word counts as two bytes', '| .word _ => 4', '| .word _ => 2'),
    ('branch not taken', 'else some (.at (index + 1) s)', 'else (target code index offset).map (Next.at · s)'),
    ('signed comparison uses unsigned', 'if a.slt b then', 'if a.ult b then'),
    ('return keeps low bit', 'read r 1#5 &&& 0xfffffffe#32', 'read r 1#5'),
    ('return to 2 counts as aligned', 'e.target &&& 3#32', 'e.target &&& 1#32'),
    ('return to 4 counts as misaligned', 'e.target &&& 3#32', 'e.target &&& 7#32'),
    ('subtract adds', '| .sub, a, b => a - b', '| .sub, a, b => a + b'),
    ('add subtracts', '| .add, a, b => a + b', '| .add, a, b => a - b'),
    ('left shift goes right', 'a <<< (b &&& 31#32)', 'a >>> (b &&& 31#32)'),
    ('left shift uses six bits', 'a <<< (b &&& 31#32)', 'a <<< (b &&& 63#32)'),
    ('unsigned comparison uses signed', 'if a.ult b then', 'if a.slt b then'),
    ('xor uses or', 'a ^^^ b', 'a ||| b'),
    ('logical right shift uses six bits', 'a >>> (b &&& 31#32)', 'a >>> (b &&& 63#32)'),
    ('logical right shift goes left', 'a >>> (b &&& 31#32)', 'a <<< (b &&& 31#32)'),
    ('arithmetic right shift uses six bits', "a.sshiftRight' (b &&& 31#32)", "a.sshiftRight' (b &&& 63#32)"),
    ('arithmetic right shift is logical', "a.sshiftRight' (b &&& 31#32)", 'a >>> (b &&& 31#32)'),
    ('or uses and', 'a ||| b', 'a &&& b'),
    ('and uses or', '| .and, a, b => a &&& b', '| .and, a, b => a ||| b'),
    ('mul gives the upper half', '| .mul, a, b => a * b', "| .mul, a, b => (a.setWidth 64 * b.setWidth 64).extractLsb' 32 32"),
    ('mulh ignores the first sign', '(a.signExtend 64 * b.signExtend 64)', '(a.setWidth 64 * b.signExtend 64)'),
    ('mulh ignores the second sign', '(a.signExtend 64 * b.signExtend 64)', '(a.signExtend 64 * b.setWidth 64)'),
    ('mulhsu takes both as signed', '(a.signExtend 64 * b.setWidth 64)', '(a.signExtend 64 * b.signExtend 64)'),
    ('mulhsu mixes up its numbers', '(a.signExtend 64 * b.setWidth 64)', '(a.setWidth 64 * b.signExtend 64)'),
    ('mulhu takes the first as signed', '(a.setWidth 64 * b.setWidth 64)', '(a.signExtend 64 * b.setWidth 64)'),
    ('div by zero gives zero', '0xffffffff#32 else a.sdiv b', '0#32 else a.sdiv b'),
    ('div by zero depends on the sign', 'if b = 0#32 then 0xffffffff#32 else a.sdiv b', 'a.smtSDiv b'),
    ('div is unsigned', 'else a.sdiv b', 'else a.udiv b'),
    ('div overflow gives the largest number', 'else a.sdiv b',
     'else if a = 0x80000000#32 ∧ b = 0xffffffff#32 then 0x7fffffff#32 else a.sdiv b'),
    ('divu by zero gives zero', '0xffffffff#32 else a.udiv b', '0#32 else a.udiv b'),
    ('divu is signed', 'else a.udiv b', 'else a.sdiv b'),
    ('rem by zero gives zero', 'then a else a.srem b', 'then 0#32 else a.srem b'),
    ('rem has the sign of the divisor', 'else a.srem b', 'else a.smod b'),
    ('rem overflow gives the dividend', 'else a.srem b',
     'else if a = 0x80000000#32 ∧ b = 0xffffffff#32 then a else a.srem b'),
    ('remu by zero gives zero', 'then a else a.umod b', 'then 0#32 else a.umod b'),
    ('remu is signed', 'else a.umod b', 'else a.srem b'),
    ('zero register reads stored value', 'if i = 0#5 then 0#32 else r i', 'r i'),
    ('write wrong register', 'if j = i then v else r j', 'if j = i + 1 then v else r j'),
    ('opcode field shifted', "let opcode := w.extractLsb' 0 7", "let opcode := w.extractLsb' 1 7"),
    ('destination field shifted', "let rd := w.extractLsb' 7 5", "let rd := w.extractLsb' 8 5"),
    ('funct3 field shifted', "let funct3 := w.extractLsb' 12 3", "let funct3 := w.extractLsb' 13 3"),
    ('first source field shifted', "let rs1 := w.extractLsb' 15 5", "let rs1 := w.extractLsb' 16 5"),
    ('second source field shifted', "let rs2 := w.extractLsb' 20 5", "let rs2 := w.extractLsb' 21 5"),
    ('funct7 field shifted', "let funct7 := w.extractLsb' 25 7", "let funct7 := w.extractLsb' 24 7"),
    ('return encoding changed', 'w = 0x00008067#32', 'w = 0x00008066#32'),
    ('lui opcode changed', 'opcode = 0x37#7', 'opcode = 0x36#7'),
    ('register opcode changed', 'opcode = 0x33#7', 'opcode = 0x32#7'),
    ('immediate opcode changed', 'opcode = 0x13#7', 'opcode = 0x12#7'),
    ('lui mask loses one bit', 'w &&& 0xfffff000#32', 'w &&& 0xffffe000#32'),
    ('immediate is zero extended', ".imm op rd rs1 ((w.extractLsb' 20 12).signExtend 32)", ".imm op rd rs1 ((w.extractLsb' 20 12).setWidth 32)"),
    ('immediate field shifted', ".imm op rd rs1 ((w.extractLsb' 20 12).signExtend 32)", ".imm op rd rs1 ((w.extractLsb' 19 12).signExtend 32)"),
    ('shift immediate altered', '.imm op rd rs1 (rs2.setWidth 32)', '.imm op rd rs1 ((rs2 + 1).setWidth 32)'),
    ('register operands swapped', '.reg op rd rs1 rs2\n  else', '.reg op rd rs2 rs1\n  else'),
    ('register execution swaps inputs', 'op.eval (read r rs1) (read r rs2)', 'op.eval (read r rs2) (read r rs1)'),
    ('immediate execution swaps inputs', 'op.eval (read r rs1) value', 'op.eval value (read r rs1)'),
    ('lui writes wrong value', '| .lui rd value => write r rd value', '| .lui rd value => write r rd (value + 1)'),
    ('zero funct7 changed', 'if funct7 = 0#7 then', 'if funct7 = 1#7 then'),
    ('alternate funct7 changed', 'funct7 = 0x20#7', 'funct7 = 0x21#7'),
    ('decode add as sub', 'if funct3 = 0#3 then some .add', 'if funct3 = 0#3 then some .sub'),
    ('decode sll as srl', 'funct3 = 1#3 then some .sll', 'funct3 = 1#3 then some .srl'),
    ('decode slt as sltu', 'funct3 = 2#3 then some .slt', 'funct3 = 2#3 then some .sltu'),
    ('decode sltu as slt', 'funct3 = 3#3 then some .sltu', 'funct3 = 3#3 then some .slt'),
    ('decode xor as or', 'funct3 = 4#3 then some .xor', 'funct3 = 4#3 then some .or'),
    ('decode srl as sra', 'funct3 = 5#3 then some .srl', 'funct3 = 5#3 then some .sra'),
    ('decode or as xor', 'funct3 = 6#3 then some .or', 'funct3 = 6#3 then some .xor'),
    ('decode and as or', 'else some .and', 'else some .or'),
    ('decode sub as add', 'funct3 = 0#3 then some .sub', 'funct3 = 0#3 then some .add'),
    ('decode sra as srl', 'funct3 = 5#3 then some .sra', 'funct3 = 5#3 then some .srl'),
    ('multiply funct7 changed', 'funct7 = 1#7', 'funct7 = 3#7'),
    ('decode mul as mulhu', 'funct3 = 0#3 then .mul', 'funct3 = 0#3 then .mulhu'),
    ('decode mulh as mulhu', 'funct3 = 1#3 then .mulh', 'funct3 = 1#3 then .mulhu'),
    ('decode mulhsu as mulh', 'funct3 = 2#3 then .mulhsu', 'funct3 = 2#3 then .mulh'),
    ('decode mulhu as mulhsu', 'funct3 = 3#3 then .mulhu', 'funct3 = 3#3 then .mulhsu'),
    ('decode div as divu', 'funct3 = 4#3 then .div', 'funct3 = 4#3 then .divu'),
    ('decode divu as div', 'funct3 = 5#3 then .divu', 'funct3 = 5#3 then .div'),
    ('decode rem as remu', 'funct3 = 6#3 then .rem', 'funct3 = 6#3 then .remu'),
    ('decode remu as rem', 'else .remu', 'else .rem'),
    ('shift by 32 decodes as a multiplication', 'let op := if funct7 = 1#7',
     'let op := if funct7 = 1#7 ∨ funct7 = 0x21#7'),
    ('mulhsu does not need the M extension', 'some (.reg .mulhsu ..) | ', ''),
    ('shift immediate funct3 changed', 'funct3 = 1#3 ∨ funct3 = 5#3', 'funct3 = 2#3 ∨ funct3 = 5#3'),
    ('right shift immediate funct3 changed', 'funct3 = 1#3 ∨ funct3 = 5#3', 'funct3 = 1#3 ∨ funct3 = 4#3'),
    ('immediate decode uses alternate funct7', '(decodeOp funct3 0#7)', '(decodeOp funct3 0x20#7)'),
    ('compressed destination field shifted', "let rd := h.extractLsb' 7 5", "let rd := h.extractLsb' 8 5"),
    ('compressed source field shifted', "let rs2 := h.extractLsb' 2 5", "let rs2 := h.extractLsb' 3 5"),
    ('compressed short destination is x0 to x7', "let rdShort : Reg := 1#2", "let rdShort : Reg := 0#2"),
    ('compressed short source is x0 to x7', "let rs2Short : Reg := 1#2", "let rs2Short : Reg := 0#2"),
    ('compressed constant is zero extended', '(bit12 ++ rs2).signExtend 32', '(bit12 ++ rs2).setWidth 32'),
    ('compressed load offset pieces swapped', "((h.extractLsb' 5 1) ++ (h.extractLsb' 10 3) ++ (h.extractLsb' 6 1) ++ 0#2)",
     "((h.extractLsb' 6 1) ++ (h.extractLsb' 10 3) ++ (h.extractLsb' 5 1) ++ 0#2)"),
    ('compressed zeros are an instruction', 'if value = 0#32 then none', 'if value = 1#32 then none'),
    ('compressed stack address pieces swapped', "((h.extractLsb' 7 4) ++ (h.extractLsb' 11 2)", "((h.extractLsb' 9 4) ++ (h.extractLsb' 7 2)"),
    ('compressed stack addition is lui', 'else if rd = 2#5 then', 'else if rd = 3#5 then'),
    ('compressed stack addition pieces swapped', "(h.extractLsb' 2 1) ++ (h.extractLsb' 6 1) ++ 0#4", "(h.extractLsb' 6 1) ++ (h.extractLsb' 2 1) ++ 0#4"),
    ('compressed lui is not shifted', '.lui rd (imm <<< 12)', '.lui rd imm'),
    ('compressed long shift is covered', 'else if bit12 = 1#1 then none', 'else if false then none'),
    ('compressed long left shift is covered', 'if funct3 = 0#3 ∧ bit12 = 0#1 then', 'if funct3 = 0#3 then'),
    ('compressed srl is sra', '.imm .srl rdShort', '.imm .sra rdShort'),
    ('compressed sub is add', 'if which = 0#2 then Op.sub', 'if which = 0#2 then Op.add'),
    ('compressed jump offset pieces swapped', "(h.extractLsb' 6 1) ++\n        (h.extractLsb' 7 1)", "(h.extractLsb' 7 1) ++\n        (h.extractLsb' 6 1)"),
    ('compressed branch offset pieces swapped', "(h.extractLsb' 10 2) ++\n        (h.extractLsb' 3 2)", "(h.extractLsb' 3 2) ++\n        (h.extractLsb' 10 2)"),
    ('compressed branches mixed up', '.branch (if funct3 = 6#3 then .eq else .ne)', '.branch (if funct3 = 6#3 then .ne else .eq)'),
    ('compressed lw offset pieces swapped', 'some (.load .word rs2Short rdShort offset)',
     "some (.load .word rs2Short rdShort (((h.extractLsb' 6 1) ++ (h.extractLsb' 10 3) ++ "
     "(h.extractLsb' 5 1) ++ 0#2).setWidth 32))"),
    ('compressed sw offset pieces swapped', 'some (.store .word rdShort rs2Short offset)',
     "some (.store .word rdShort rs2Short (((h.extractLsb' 6 1) ++ (h.extractLsb' 10 3) ++ "
     "(h.extractLsb' 5 1) ++ 0#2).setWidth 32))"),
    ('compressed stack load offset pieces swapped',
     "((h.extractLsb' 2 2) ++ bit12 ++ (h.extractLsb' 4 3) ++ 0#2)",
     "((h.extractLsb' 4 2) ++ bit12 ++ (h.extractLsb' 2 3) ++ 0#2)"),
    ('compressed stack load into x0', 'funct3 = 2#3 ∧ rd ≠ 0#5', 'funct3 = 2#3'),
    ('compressed stack store offset shifted', "((h.extractLsb' 7 2) ++ (h.extractLsb' 9 4) ++ 0#2)", "((h.extractLsb' 11 2) ++ (h.extractLsb' 7 4) ++ 0#2)"),
    ('compressed jump to a register is a sum', 'else if rs2 = 0#5 then none', 'else if false then none'),
    ('compressed return through another register', 'if h = 0x8082#16 then some .ret', "if h &&& 0xf07f#16 = 0x8002#16 then some .ret"),
    ('compressed copy is a sum', 'if bit12 = 0#1 then 0#5 else rd', 'rd'),
    ('step advances two instructions', 'some (.at (index + 1) ⟨exec r i, s.mem⟩)', 'some (.at (index + 2) ⟨exec r i, s.mem⟩)'),
]


ARM_MODEL = Path('Matchmark/Trusted/Armv6M.lean')
ARM_MODEL_MISTAKES = [
    ('arm lsls register encoding', '0x102#10', '0x105#10'),
    ('arm asrs register encoding', '0x104#10', '0x105#10'),
    ('arm rors register encoding', '0x107#10', '0x105#10'),
    ('arm shift amount six bits', "v.extractLsb' 0 8", "v.extractLsb' 0 6"),
    ('arm shift amount seven bits', "v.extractLsb' 0 8", "v.extractLsb' 0 7"),
    ('arm shift amount nine bits', "v.extractLsb' 0 8", "v.extractLsb' 0 9"),
    ('arm lsls register shifts right', 'shift .left s.flags (s.regs (low d))',
     'shift .right s.flags (s.regs (low d))'),
    ('arm asrs register shifts left', 'shift .signed s.flags (s.regs (low d))',
     'shift .left s.flags (s.regs (low d))'),
    ('arm rors rotates left', 'value.rotateRight n', 'value.rotateLeft n'),
    ('arm rors carry bit zero', '| .rotate => result.getLsbD 31', '| .rotate => result.getLsbD 0'),
    ('arm rors carry multiple of 32', 'if n = 0 then f.c',
     'if n = 0 ∨ (kind = .rotate ∧ n % 32 = 0) then f.c'),
    ('arm rors swaps registers', 'shift .rotate s.flags (s.regs (low d)) (registerAmount (s.regs (low m)))',
     'shift .rotate s.flags (s.regs (low m)) (registerAmount (s.regs (low d)))'),
    ('arm rors changes overflow', 'shift .rotate s.flags (s.regs (low d))',
     'shift .rotate { s.flags with v := !s.flags.v } (s.regs (low d))'),
    ('arm adcs encoding', '0x105#10', '0x125#10'),
    ('arm sbcs encoding', '0x106#10', '0x126#10'),
    ('arm carry sum ignores the carry', 'a + b + BitVec.ofNat 32 f.c.toNat', 'a + b'),
    ('arm carry sum C ignores the carry', 'a.toNat + b.toNat + f.c.toNat', 'a.toNat + b.toNat'),
    ('arm carry sum C needs more than 2^32', 'decide (2 ^ 32 ≤ a.toNat', 'decide (2 ^ 32 < a.toNat'),
    ('arm carry sum overflow of different signs', '(a.getLsbD 31 == b.getLsbD 31) && (result.getLsbD 31',
     '(a.getLsbD 31 != b.getLsbD 31) && (result.getLsbD 31'),
    ('arm carry sum keeps N and Z',
     '(result.getLsbD 31 != a.getLsbD 31)\n  (result, { nz f result with',
     '(result.getLsbD 31 != a.getLsbD 31)\n  (result, { f with'),
    ('arm adcs adds the inverse', 'addWithCarry s.flags (s.regs (low d)) (s.regs (low m))',
     'addWithCarry s.flags (s.regs (low d)) (~~~(s.regs (low m)))'),
    ('arm sbcs adds', 'addWithCarry s.flags (s.regs (low d)) (~~~(s.regs (low m)))',
     'addWithCarry s.flags (s.regs (low d)) (s.regs (low m))'),
    ('arm sbcs negates', '(~~~(s.regs (low m)))\n    ⟨write', '(0#32 - s.regs (low m))\n    ⟨write'),
    ('arm sbcs registers swapped', '(s.regs (low d)) (~~~(s.regs (low m)))', '(s.regs (low m)) (~~~(s.regs (low d)))'),
    ('arm cmp constant encoding', "w.extractLsb' 11 5 = 0x05#5", "w.extractLsb' 11 5 = 0x03#5"),
    ('arm cmp register encoding', '0x10a#10', '0x112#10'),
    ('arm cmn encoding', '0x10b#10', '0x113#10'),
    ('arm tst encoding', '0x108#10', '0x110#10'),
    ('arm cmp high encoding', "w.extractLsb' 8 8 = 0x45#8", "w.extractLsb' 8 8 = 0x46#8"),
    ('arm cmp high accepts low pair', 'n < 15 ∧ m < 15 ∧ ¬ (n < 8 ∧ m < 8)',
     'n < 15 ∧ m < 15 ∧ ¬ (n < 0 ∧ m < 0)'),
    ('arm cmp high accepts pc',
     'if h : n < 15 ∧ m < 15 ∧ ¬ (n < 8 ∧ m < 8) then some (.cmp ⟨n, h.1⟩ ⟨m, h.2.1⟩) else none',
     'if n < 16 ∧ m < 16 ∧ ¬ (n < 8 ∧ m < 8) then some (.cmp ⟨n % 15, by omega⟩ ⟨m % 15, by omega⟩) else none'),
    ('arm cmp high first register bit', "let n := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3)",
     "let n := (w.extractLsb' 6 1 ++ w.extractLsb' 0 3)"),
    ('arm cmp high second register bit',
     "let n := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat\n    let m := (w.extractLsb' 3 4).toNat",
     "let n := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat\n    let m := (w.extractLsb' 3 3).toNat"),
    ('arm cmp registers swapped', 'arithmetic s.flags (s.regs n) (s.regs m) true',
     'arithmetic s.flags (s.regs m) (s.regs n) true'),
    ('arm cmn subtracts', 'arithmetic s.flags (s.regs (low n)) (s.regs (low m)) false).2',
     'arithmetic s.flags (s.regs (low n)) (s.regs (low m)) true).2'),
    ('arm tst clears carry', 'nz s.flags (s.regs (low n) &&& s.regs (low m))',
     'nz { s.flags with c := false } (s.regs (low n) &&& s.regs (low m))'),
    ('arm tst computes or', 'nz s.flags (s.regs (low n) &&& s.regs (low m))',
     'nz s.flags (s.regs (low n) ||| s.regs (low m))'),
    ('arm cmp constant sign extension', '(s.regs (low n)) (i.setWidth 32) true).2',
     '(s.regs (low n)) (i.signExtend 32) true).2'),
    ('arm cmp writes result', '⟨s.regs, (arithmetic s.flags (s.regs n) (s.regs m) true).2⟩',
     '⟨write s.regs n ((arithmetic s.flags (s.regs n) (s.regs m) true).1), '
     '(arithmetic s.flags (s.regs n) (s.regs m) true).2⟩'),
    ('arm lsls constant encoding', "w.extractLsb' 11 5 = 0x00#5", "w.extractLsb' 11 5 = 0x03#5"),
    ('arm lsrs constant encoding', "w.extractLsb' 11 5 = 0x01#5", "w.extractLsb' 11 5 = 0x03#5"),
    ('arm asrs constant encoding', "w.extractLsb' 11 5 = 0x02#5", "w.extractLsb' 11 5 = 0x03#5"),
    ('arm shift constant field', "let amount := w.extractLsb' 6 5", "let amount := w.extractLsb' 5 5"),
    ('arm right constant zero', 'if amount = 0#5 then 32 else amount.toNat',
     'if amount = 0#5 then 0 else amount.toNat'),
    ('arm left constant carry', 'value.getLsbD (32 - n)', 'value.getLsbD (31 - n)'),
    ('arm signed constant carry', 'value.getLsbD (min n 32 - 1)', 'value.getLsbD (min n 32 - 2)'),
    ('arm signed constant fills zero', '| .signed => value.sshiftRight n', '| .signed => value >>> n'),
    ('arm left constant shifts right', '| .left => value <<< n', '| .left => value >>> n'),
    ('arm constant shift changes overflow', 'shift .left s.flags (s.regs (low m)) amount.toNat',
     'shift .left { s.flags with v := !s.flags.v } (s.regs (low m)) amount.toNat'),
    ('arm adds imm3 encoding', '0x0e#7', '0x0a#7'),
    ('arm subs imm3 encoding', '0x0f#7', '0x0b#7'),
    ('arm adds imm8 encoding', '0x06#5', '0x02#5'),
    ('arm subs imm8 encoding', '0x07#5', '0x03#5'),
    ('arm rsbs encoding', '0x109#10', '0x108#10'),
    ('arm imm3 field', "let rm := w.extractLsb' 6 3", "let rm := w.extractLsb' 5 3"),
    ('arm imm8 register field', "some (.addsConst (w.extractLsb' 8 3) (w.extractLsb' 8 3)",
     "some (.addsConst (w.extractLsb' 7 3) (w.extractLsb' 7 3)"),
    ('arm imm8 sign extension', '(s.regs (low n)) (i.setWidth 32) false', '(s.regs (low n)) (i.signExtend 32) false'),
    ('arm rsbs reversed', 'arithmetic s.flags 0#32 (s.regs (low n)) true',
     'arithmetic s.flags (s.regs (low n)) 0#32 true'),
    ('arm constant add preserves carry', '⟨write s.regs (low d) v, f⟩\n  | .subsConst',
     '⟨write s.regs (low d) v, { f with c := s.flags.c }⟩\n  | .subsConst'),
    ('arm constant sub preserves overflow', '⟨write s.regs (low d) v, f⟩\n  | .rsbs',
     '⟨write s.regs (low d) v, { f with v := s.flags.v }⟩\n  | .rsbs'),
    ('arm adds encoding', '0x0c#7', '0x0e#7'),
    ('arm subs encoding', '0x0d#7', '0x0e#7'),
    ('arm movs encoding', '0x04#5', '0x05#5'),
    ('arm ands encoding', '0x100#10', '0x102#10'),
    ('arm eors encoding', '0x101#10', '0x102#10'),
    ('arm orrs encoding', '0x10c#10', '0x102#10'),
    ('arm bics encoding', '0x10e#10', '0x102#10'),
    ('arm mvns encoding', '0x10f#10', '0x102#10'),
    ('arm lsrs encoding', '0x103#10', '0x102#10'),
    ('arm bx encoding', '0x08e#9', '0x08f#9'),
    ('arm adds execution', '| .adds d n m =>\n    let (v, f) := arithmetic s.flags (s.regs (low n)) (s.regs (low m)) false', '| .adds d n m =>\n    let (v, f) := arithmetic s.flags (s.regs (low n)) (s.regs (low m)) true'),
    ('arm subs execution', '| .subs d n m =>\n    let (v, f) := arithmetic s.flags (s.regs (low n)) (s.regs (low m)) true', '| .subs d n m =>\n    let (v, f) := arithmetic s.flags (s.regs (low n)) (s.regs (low m)) false'),
    ('arm movs execution', 'let v := i.setWidth 32', 'let v := i.setWidth 32 + 1'),
    ('arm ands execution', 'let v := s.regs (low d) &&& s.regs (low m)', 'let v := s.regs (low d) ||| s.regs (low m)'),
    ('arm eors execution', 'let v := s.regs (low d) ^^^ s.regs (low m)', 'let v := s.regs (low d) ||| s.regs (low m)'),
    ('arm orrs execution', 'let v := s.regs (low d) ||| s.regs (low m)', 'let v := s.regs (low d) &&& s.regs (low m)'),
    ('arm bics execution', 'let v := s.regs (low d) &&& ~~~(s.regs (low m))', 'let v := s.regs (low d) &&& (s.regs (low m))'),
    ('arm mvns execution', 'let v := ~~~(s.regs (low m))', 'let v := (s.regs (low m))'),
    ('arm lsrs execution', '| .right => value >>> n', '| .right => value <<< n'),
    ('arm bx execution', 'if address.getLsbD 0 then some (.exit', 'if !address.getLsbD 0 then some (.exit'),
    ('arm rd field', "let rd := w.extractLsb' 0 3", "let rd := w.extractLsb' 1 3"),
    ('arm rn field', "let rn := w.extractLsb' 3 3", "let rn := w.extractLsb' 4 3"),
    ('arm rm field', "let rm := w.extractLsb' 6 3", "let rm := w.extractLsb' 7 3"),
    ('arm movs register field', "some (.movs (w.extractLsb' 8 3)", "some (.movs (w.extractLsb' 7 3)"),
    ('arm movs immediate field', "some (.movs (w.extractLsb' 8 3) (w.extractLsb' 0 8))",
     "some (.movs (w.extractLsb' 8 3) (w.extractLsb' 1 8))"),
    ('arm negative flag', 'n := v.getLsbD 31', 'n := v.getLsbD 30'),
    ('arm zero flag', 'z := v == 0#32', 'z := v != 0#32'),
    ('arm sum carry', 'else result.ult a', 'else !result.ult a'),
    ('arm sum carry missed for a sum of zero', 'else result.ult a', 'else result.ult a && result != 0#32'),
    ('arm difference overflow as adding the negation', 'if subtract then (sa != sb) && (sr != sa)',
     'if subtract then (sa == (-b).getLsbD 31) && (sr != sa)'),
    ('arm signed shift over 32 clears carry', '| .signed => value.getLsbD (min n 32 - 1)',
     '| .signed => if n ≤ 32 then value.getLsbD (n - 1) else false'),
    ('arm difference carry', 'if subtract then !(a.ult b)', 'if subtract then a.ult b'),
    ('arm sum overflow', 'else (sa == sb) && (sr != sa)', 'else (sa != sb) && (sr != sa)'),
    ('arm difference overflow', 'if subtract then (sa != sb) && (sr != sa)', 'if subtract then (sa == sb) && (sr != sa)'),
    ('arm shift zero carry', 'if n = 0 then f.c', 'if n = 0 then false'),
    ('arm shift 32 carry', 'n ≤ 32 then value.getLsbD (n - 1)', 'n < 32 then value.getLsbD (n - 1)'),
    ('arm shift over 32 carry', 'then value.getLsbD (n - 1) else false', 'then value.getLsbD (n - 1) else true'),
    ('arm shift last bit', 'value.getLsbD (n - 1)', 'value.getLsbD n'),
    ('arm shift amount width', "v.extractLsb' 0 8", "v.extractLsb' 0 5"),
    ('arm preserved carry', '{ f with n := v.getLsbD 31, z := v == 0#32 }', '{ f with n := v.getLsbD 31, z := v == 0#32, c := false }'),
    ('arm preserved overflow', '{ f with n := v.getLsbD 31, z := v == 0#32 }', '{ f with n := v.getLsbD 31, z := v == 0#32, v := false }'),
    ('arm write register', 'if j = i then v else r j', 'if j = i + 1 then v else r j'),
    ('arm low register', '⟨r.toNat, by have := r.isLt; omega⟩', '⟨(r.toNat + 1) % 15, by omega⟩'),
    ('arm step index', 'some (.at (index + 1) (exec s i))', 'some (.at (index + 2) (exec s i))'),
    ('arm return mask', 'address &&& 0xfffffffe#32', 'address &&& 0xfffffffc#32'),
    ('arm even return', 's⟩) else none\n  | some (.branch', 's⟩) else some (.exit ⟨address, s⟩)\n  | some (.branch'),
    ('arm bx returns through lr', 'let address := s.regs m', 'let address := s.regs 14'),
    ('arm bx with pc', 'if h : m < 15 then some (.bx ⟨m, h⟩)', 'if h : m % 15 < 15 then some (.bx ⟨m % 15, h⟩)'),
    ('arm bx ignores reserved bits', '0x08e#9 ∧ rd = 0#3', '0x08e#9'),
    ('arm bhi and bls swapped', '| .hi => f.c && !f.z\n  | .ls => !f.c || f.z', '| .ls => f.c && !f.z\n  | .hi => !f.c || f.z'),
    ('arm bge as N = 0', '| .ge => f.n == f.v', '| .ge => !f.n'),
    ('arm blt as N = 1', '| .lt => f.n != f.v', '| .lt => f.n'),
    ('arm bgt without Z', '| .gt => !f.z && (f.n == f.v)', '| .gt => f.n == f.v'),
    ('arm ble without Z', '| .le => f.z || (f.n != f.v)', '| .le => f.n != f.v'),
    ('arm bcs and bcc swapped', '.cs, .cc, .mi', '.cc, .cs, .mi'),
    ('arm condition 1110 as always', "(Condition.decode (w.extractLsb' 8 4)).map",
     "if w.extractLsb' 8 4 = 14#4 then some (.jump ((w.extractLsb' 0 8).signExtend 11)) else\n"
     "    (Condition.decode (w.extractLsb' 8 4)).map"),
    ('arm branch condition inverted', 'if c.holds s.flags then (target', 'if !c.holds s.flags then (target'),
    ('arm branch counted from k + 1', 'let place := (index : Int) + 2 + offset', 'let place := (index : Int) + 1 + offset'),
    ('arm branch offset without sign', 'then (target code index offset.toInt).map', 'then (target code index offset.toNat).map'),
    ('arm b offset without sign', '| some (.jump offset) => (target code index offset.toInt).map',
     '| some (.jump offset) => (target code index offset.toNat).map'),
    ('arm branch not taken stays', 'else some (.at (index + 1) s)\n', 'else some (.at index s)\n'),
    ('arm branch before the code', 'if 0 ≤ place ∧ place.toNat', 'if place.toNat'),
    ('arm branch behind the code', 'place.toNat < code.length', 'place.toNat ≤ code.length'),
    ('arm branch into an instruction', ' ∧ !secondHalf code place.toNat then', ' then'),
    ('arm every halfword behind a wide one', '(code[place]?.any wide) && !secondHalf code place', 'code[place]?.any wide'),
    ('arm wide from f000', '(0xe800#16).ule w', '(0xf000#16).ule w'),
    ('arm branch encoding', '0xd#4', '0xc#4'),
    ('arm branch condition field', "Condition.decode (w.extractLsb' 8 4)", "Condition.decode (w.extractLsb' 7 4)"),
    ('arm b encoding', '0x1c#5', '0x1d#5'),
    ('arm b offset field', "some (.jump (w.extractLsb' 0 11))", "some (.jump ((w.extractLsb' 0 10).setWidth 11))"),
    ('arm sxth encoding', '0x2c8#10', '0x2d8#10'),
    ('arm sxtb encoding', '0x2c9#10', '0x2d9#10'),
    ('arm uxth encoding', '0x2ca#10', '0x2da#10'),
    ('arm uxtb encoding', '0x2cb#10', '0x2db#10'),
    ('arm rev encoding', '0x2e8#10', '0x2f8#10'),
    ('arm rev16 encoding', '0x2e9#10', '0x2f9#10'),
    ('arm revsh encoding', '0x2eb#10', '0x2fb#10'),
    ('arm sxth zero extends', "| .sxth => (x.extractLsb' 0 16).signExtend 32", "| .sxth => (x.extractLsb' 0 16).setWidth 32"),
    ('arm sxtb zero extends', "| .sxtb => (x.extractLsb' 0 8).signExtend 32", "| .sxtb => (x.extractLsb' 0 8).setWidth 32"),
    ('arm uxth sign extends', "| .uxth => (x.extractLsb' 0 16).setWidth 32", "| .uxth => (x.extractLsb' 0 16).signExtend 32"),
    ('arm uxtb sign extends', "| .uxtb => (x.extractLsb' 0 8).setWidth 32", "| .uxtb => (x.extractLsb' 0 8).signExtend 32"),
    ('arm sxth takes the high halfword', "| .sxth => (x.extractLsb' 0 16).signExtend 32", "| .sxth => (x.extractLsb' 16 16).signExtend 32"),
    ('arm uxtb takes the second byte', "| .uxtb => (x.extractLsb' 0 8).setWidth 32", "| .uxtb => (x.extractLsb' 8 8).setWidth 32"),
    ('arm rev keeps the order in a halfword', "| .rev => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8", "| .rev => x.extractLsb' 8 8 ++ x.extractLsb' 0 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8"),
    ('arm rev16 swaps the halfwords', "| .rev16 => x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 0 8 ++ x.extractLsb' 8 8", "| .rev16 => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8"),
    ('arm revsh zero extends', "| .revsh => (x.extractLsb' 0 8 ++ x.extractLsb' 8 8).signExtend 32", "| .revsh => (x.extractLsb' 0 8 ++ x.extractLsb' 8 8).setWidth 32"),
    ('arm revsh keeps the order', "| .revsh => (x.extractLsb' 0 8 ++ x.extractLsb' 8 8).signExtend 32", "| .revsh => (x.extractLsb' 8 8 ++ x.extractLsb' 0 8).signExtend 32"),
    ('arm byte instructions read the destination', 'op.eval (s.regs (low m))', 'op.eval (s.regs (low d))'),
    ('arm byte instructions set N and Z', '(op.eval (s.regs (low m))), s.flags⟩', '(op.eval (s.regs (low m))), nz s.flags (op.eval (s.regs (low m)))⟩'),
    ('arm add destination high bit dropped', "0x44#8 then\n    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat",
     "0x44#8 then\n    let d := (w.extractLsb' 0 3).toNat"),
    ('arm mov destination high bit dropped', "0x46#8 then\n    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat",
     "0x46#8 then\n    let d := (w.extractLsb' 0 3).toNat"),
    ('arm add source high bit dropped',
     "0x44#8 then\n    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat\n"
     "    let m := (w.extractLsb' 3 4).toNat",
     "0x44#8 then\n    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat\n"
     "    let m := (w.extractLsb' 3 3).toNat"),
    ('arm mov source high bit dropped',
     "0x46#8 then\n    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat\n"
     "    let m := (w.extractLsb' 3 4).toNat",
     "0x46#8 then\n    let d := (w.extractLsb' 7 1 ++ w.extractLsb' 0 3).toNat\n"
     "    let m := (w.extractLsb' 3 3).toNat"),
    ('arm mov source and destination exchanged', 'some (.mov ⟨d, h.1⟩ ⟨m, h.2⟩)',
     'some (.mov ⟨m, h.2⟩ ⟨d, h.1⟩)'),
    ('arm add source and destination exchanged', 'some (.add ⟨d, h.1⟩ ⟨m, h.2⟩)',
     'some (.add ⟨m, h.2⟩ ⟨d, h.1⟩)'),
    ('arm add decoded as mov', 'some (.add ⟨d, h.1⟩ ⟨m, h.2⟩)',
     'some (.mov ⟨d, h.1⟩ ⟨m, h.2⟩)'),
    ('arm add executed as mov', 'put s.regs d (s.regs d + s.regs m)',
     'put s.regs d (s.regs m)'),
    ('arm add adds the carry', 'put s.regs d (s.regs d + s.regs m)',
     'put s.regs d (s.regs d + s.regs m + BitVec.ofNat 32 s.flags.c.toNat)'),
    ('arm mov sets N and Z', '| .mov d m => ⟨put s.regs d (s.regs m), s.flags⟩',
     '| .mov d m => ⟨put s.regs d (s.regs m), nz s.flags (s.regs m)⟩'),
    ('arm add sets the flags', '⟨put s.regs d (s.regs d + s.regs m), s.flags⟩',
     '⟨put s.regs d (s.regs d + s.regs m), (addWithCarry { s.flags with c := false } (s.regs d) (s.regs m)).2⟩'),
    ('arm sp not aligned after a write', 'if i.val = 13 then v &&& 0xfffffffc#32 else v',
     'v'),
    ('arm sp aligned to eight', 'v &&& 0xfffffffc#32 else v',
     'v &&& 0xfffffff8#32 else v'),
    ('arm sp keeps bit one', 'v &&& 0xfffffffc#32 else v',
     'v &&& 0xfffffffe#32 else v'),
    ('arm lr aligned instead of sp', 'if i.val = 13 then v &&& 0xfffffffc#32',
     'if i.val = 14 then v &&& 0xfffffffc#32'),
    ('arm mov lets pc in', 'if h : d < 15 ∧ m < 15 then some (.mov ⟨d, h.1⟩ ⟨m, h.2⟩)',
     'if d < 16 ∧ m < 16 then some (.mov ⟨d % 15, by omega⟩ ⟨m % 15, by omega⟩)'),
    ('arm add lets pc in', 'if h : d < 15 ∧ m < 15 then some (.add ⟨d, h.1⟩ ⟨m, h.2⟩)',
     'if d < 16 ∧ m < 16 then some (.add ⟨d % 15, by omega⟩ ⟨m % 15, by omega⟩)'),
    ('arm nop encoding', 'w = 0xbf00#16',
     'w = 0xbf10#16'),
    ('arm other hints are nop', 'w = 0xbf00#16',
     'w &&& 0xff0f#16 = 0xbf00#16'),
    ('arm nop changes flags', '| .nop => s',
     '| .nop => ⟨s.regs, { s.flags with c := !s.flags.c }⟩'),
    ('arm nop writes a register', '| .nop => s',
     '| .nop => ⟨put s.regs ⟨8, by decide⟩ 0#32, s.flags⟩'),
    ('arm load encoding', "w.extractLsb' 11 5 = 0x09#5", "w.extractLsb' 11 5 = 0x0b#5"),
    ('arm load register field', "some (.ldrPc (w.extractLsb' 8 3) (w.extractLsb' 0 8))",
     "some (.ldrPc (w.extractLsb' 7 3) (w.extractLsb' 0 8))"),
    ('arm load offset field', "some (.ldrPc (w.extractLsb' 8 3) (w.extractLsb' 0 8))",
     "some (.ldrPc (w.extractLsb' 8 3) (w.extractLsb' 1 8))"),
    ('arm load address not rounded', '(2 * index + 4) / 4 * 2', '(2 * index + 4) / 2'),
    ('arm load address without four', '(2 * index + 4) / 4 * 2', '(2 * index) / 4 * 2'),
    ('arm load address with eight', '(2 * index + 4) / 4 * 2', '(2 * index + 8) / 4 * 2'),
    ('arm load offset not times four', '+ 2 * offset.toNat', '+ offset.toNat / 2'),
    ('arm load offset times two', '+ 2 * offset.toNat', '+ offset.toNat'),
    ('arm load halves exchanged', 'some (upper ++ lower)', 'some (lower ++ upper)'),
    ('arm load reads the halfword before', 'match code[first]?, code[first + 1]? with',
     'match code[first - 1]?, code[first]? with'),
    ('arm load word outside the list is zero', '| some lower, some upper => some (upper ++ lower)\n  | _, _ => none',
     '| some lower, some upper => some (upper ++ lower)\n  | _, _ => some 0'),
    ('arm load upper half outside the list is zero', 'match code[first]?, code[first + 1]? with',
     'match code[first]?, some (code[first + 1]?.getD 0) with'),
    ('arm load changes flags', 'fun v => .at (index + 1) ⟨write s.regs (low t) v, s.flags⟩',
     'fun v => .at (index + 1) ⟨write s.regs (low t) v, nz s.flags v⟩'),
    ('arm load writes r0', 'fun v => .at (index + 1) ⟨write s.regs (low t) v, s.flags⟩',
     'fun v => .at (index + 1) ⟨write s.regs (low 0) v, s.flags⟩'),
    ('arm load ignores align', 'if aligned then (literal code index offset)',
     'if true then (literal code index offset)'),
    ('arm load skips an instruction', '.map fun v => .at (index + 1)', '.map fun v => .at (index + 2)'),
]

# These mistakes target the Arm statement and its Lean-text writer.
ARM = Path('Matchmark/Trusted/ArmClaim.lean')
CHALLENGE = Path('Matchmark/Trusted/Challenge.lean')
ARM_MISTAKES = [
    ('arm flag n reads z', ARM, '| .n => flags.n', '| .n => flags.z'),
    ('arm flag z reads c', ARM, '| .z => flags.z', '| .z => flags.c'),
    ('arm flag c reads v', ARM, '| .c => flags.c', '| .c => flags.v'),
    ('arm flag v reads n', ARM, '| .v => flags.v', '| .v => flags.n'),
    ('arm below allows equal', ARM, '(s.regs reg).toNat < value.toNat', '(s.regs reg).toNat ≤ value.toNat'),
    ('arm bit uses wrong index', ARM, 'getLsbD index.val', 'getLsbD (index.val + 1)'),
    ('arm allows only first condition', ARM, '∀ cond ∈ c.assume, cond.Holds s',
     'match c.assume with | [] => True | cond :: _ => cond.Holds s'),
    ('arm agree ignores target', ARM, 'a.target = b.target ∧\n    ', ''),
    ('arm agree ignores registers', ARM,
     '(∀ i : Reg, i ∉ c.mayDiffer → a.state.regs i = b.state.regs i) ∧\n    ', ''),
    ('arm agree ignores flags', ARM, ' ∧\n    (c.compareFlags = true → a.state.flags = b.state.flags)', ''),
    ('arm equivalent permits no input', ARM, '  someInput : ∃ s, c.Allows s\n', ''),
    ('arm different ignores conditions', ARM, 'c.Allows s ∧ Returns c.left', 'Returns c.left'),
    ('arm writes eq as below', CHALLENGE, 's!".eq {armReg r} {word v}"', 's!".below {armReg r} {word v}"'),
    ('arm writes below as eq', CHALLENGE, 's!".below {armReg r} {word v}"', 's!".eq {armReg r} {word v}"'),
    ('arm writes bit as eq', CHALLENGE, 's!".bit {armReg r} ⟨{i.val}, by decide⟩ {v}"',
     's!".eq {armReg r} 0x00000000#32"'),
    ('arm writes flag as eq', CHALLENGE, 's!".flag {armFlag f} {v}"', 's!".eq ⟨0, by decide⟩ 0x00000000#32"'),
    ('arm equivalent ignores align', ARM,
     'Returns c.left c.align a 0 s ∧ Returns c.right c.align b 0 s ∧ c.Agree a b',
     'Returns c.left true a 0 s ∧ Returns c.right true b 0 s ∧ c.Agree a b'),
    ('arm different ignores align', ARM,
     'c.Allows s ∧ Returns c.left c.align a 0 s ∧ Returns c.right c.align b 0 s',
     'c.Allows s ∧ Returns c.left true a 0 s ∧ Returns c.right true b 0 s'),
    ('arm writes no align', CHALLENGE, '(if c.align then "  align := true\\n" else "")', '""'),
    ('arm writes align always', CHALLENGE, '(if c.align then "  align := true\\n" else "")', '"  align := true\\n"'),
]

CLAIM = Path('Matchmark/Trusted/Claim.lean')
MEMORY_CLAIM_MISTAKES = [
    ('multipleOf always holds', CLAIM, '(read r reg).toNat % n = 0', 'True'),
    ('multipleOf reads hidden x0', CLAIM, '(read r reg).toNat % n = 0', '(r reg).toNat % n = 0'),
    ('apart always holds', CLAIM, '∀ address, ¬ ((a.region r).Has address 1 ∧ (b.region r).Has address 1)', 'True'),
    ('apart checks only first byte', CLAIM, '∀ address, ¬ ((a.region r).Has address 1 ∧ (b.region r).Has address 1)', '¬ ((a.region r).Has (b.region r).base 1)'),
    ('apart compares itself', CLAIM, '(b.region r).Has address 1', '(a.region r).Has address 1'),
    ('statement drops condition', CHALLENGE, '{list cond c.assume}',
     '{list cond (c.assume.filter (fun | .multipleOf .. => false | _ => true))}'),
    ('statement omits multipleOf', CHALLENGE, 's!".multipleOf {reg r} {n}"', 's!".eq {reg r} 0x00000000#32"'),
    ('statement duplicates apart part', CHALLENGE, 's!".apart {part a} {part b}"', 's!".apart {part a} {part a}"'),
    ('claim uses end registers', CLAIM, 'Returns c.left (c.parts s.regs) a 0 s', 'Returns c.left (c.parts a.regs) a 0 s'),
    ('claim ignores offset', CLAIM, 'read r p.reg + p.offset', 'read r p.reg'),
    ('claim permits writes to read parts', CLAIM, 'p.access != .read', 'true'),
    ('claim increases size', CLAIM, 'p.size, p.access', 'p.size + 1, p.access'),
    ('claim ignores memory', CLAIM,
     '∀ address, ¬ c.mayDifferAt r address → a.mem address = b.mem address',
     '∀ _address : Word, True'),
    ('claim any scratch excludes byte', CLAIM,
     '(∃ p ∈ c.memory, (p.region r).Has address 1) ∧\n  ∀ p ∈ c.memory, (p.region r).Has address 1 → p.access = .scratch',
     '∃ p ∈ c.memory, (p.region r).Has address 1 ∧ p.access = .scratch'),
    ('claim ignores outside bytes', CLAIM,
     '(∃ p ∈ c.memory, (p.region r).Has address 1) ∧\n  ∀ p ∈ c.memory, (p.region r).Has address 1 → p.access = .scratch',
     '∀ p ∈ c.memory, (p.region r).Has address 1 → p.access = .scratch'),
    ('claim writer omits memory', CHALLENGE,
     's!"  memory := {list part c.memory}\\n"', '""'),
    ('claim writer swaps write and scratch', CHALLENGE,
     '| .write => ".write" | .scratch => ".scratch"',
     '| .write => ".scratch" | .scratch => ".write"'),
    ('claim excludes by parts with four bytes', CLAIM,
     '∀ p ∈ c.memory, (p.region r).Has address 1 → p.access = .scratch',
     '∀ p ∈ c.memory, (p.region r).Has address 4 → p.access = .scratch'),
    ('claim reads x0 as any register', CLAIM, 'read r p.reg + p.offset', 'r p.reg + p.offset'),
    ('claim writer drops later parts', CHALLENGE, '{list part c.memory}', '{list part (c.memory.take 2)}'),
    ('claim writer forgets the register', CHALLENGE, 's!"⟨{reg p.reg}, ', 's!"⟨{reg 0#5}, '),
    ('statement shifts register names', CHALLENGE, 's!"{r.toNat}#5"', 's!"{r.toNat + 1}#5"'),
    ('given numbers ignore offset', CLAIM, 'read s.regs k.reg + k.offset + BitVec.ofNat 32 x.2',
     'read s.regs k.reg + BitVec.ofNat 32 x.2'),
    ('given numbers all at the first byte', CLAIM, 'read s.regs k.reg + k.offset + BitVec.ofNat 32 x.2',
     'read s.regs k.reg + k.offset'),
    ('given numbers one byte later', CLAIM, 'read s.regs k.reg + k.offset + BitVec.ofNat 32 x.2',
     'read s.regs k.reg + k.offset + BitVec.ofNat 32 (x.2 + 1)'),
    ('given numbers in reverse byte order', CLAIM, 'read s.regs k.reg + k.offset + BitVec.ofNat 32 x.2',
     'read s.regs k.reg + k.offset + BitVec.ofNat 32 (k.bytes.length - 1 - x.2)'),
    ('given numbers read hidden x0', CLAIM, 'read s.regs k.reg + k.offset', 's.regs k.reg + k.offset'),
    ('allows ignores given numbers', CLAIM, ' ∧ ∀ k ∈ c.known, k.Holds s', ''),
    ('allows uses only the first given part', CLAIM, '∀ k ∈ c.known, k.Holds s', '∀ k ∈ c.known.take 1, k.Holds s'),
    ('statement omits given numbers', CHALLENGE, 's!"  known := {list known c.known}\\n"', '""'),
    ('statement reverses given numbers', CHALLENGE, 'k.bytes}⟩', 'k.bytes.reverse}⟩'),
    ('statement drops given offset', CHALLENGE, '{word k.offset}', '{word 0#32}'),
    ('statement drops later given parts', CHALLENGE, '{list known c.known}', '{list known (c.known.take 1)}'),
    ('signed range one too wide at the top', CLAIM, '(read r reg).toInt < 2 ^ (bits - 1)',
     '(read r reg).toInt ≤ 2 ^ (bits - 1)'),
    ('signed range one too wide at the bottom', CLAIM, '-(2 ^ (bits - 1) : Int) ≤',
     '-(2 ^ (bits - 1) + 1 : Int) ≤'),
    ('signed reads the register as unsigned', CLAIM,
     '-(2 ^ (bits - 1) : Int) ≤ (read r reg).toInt ∧ (read r reg).toInt < 2 ^ (bits - 1)',
     '-(2 ^ (bits - 1) : Int) ≤ ((read r reg).toNat : Int) ∧ ((read r reg).toNat : Int) < 2 ^ (bits - 1)'),
    ('statement drops a signed condition', CHALLENGE, '{list cond c.assume}',
     '{list cond (c.assume.filter (fun | .signed .. => false | _ => true))}'),
]

CLAIM_FILE = Path('Matchmark/Trusted/ClaimFile.lean')
FILE_MISTAKES = [
    ('memory offset ignored', 'BitVec.ofInt 32 i', '0#32'),
    ('memory multipleOf drops a second condition', '| none, some r, none, none, some n =>', '| none, some r, _, _, some n =>'),
    ('signed 8 and 16 exchanged', 'return .signed reg bits', 'return .signed reg (24 - bits)'),
    ('memory offset sign lost', 'BitVec.ofInt 32 i', 'BitVec.ofNat 32 i.natAbs'),
    ('memory write becomes scratch', '| "write" => .ok Access.write', '| "write" => .ok Access.scratch'),
    ('memory read becomes write', '| "read" => .ok Access.read', '| "read" => .ok Access.write'),
    ('memory duplicate names accepted', '(names.take i).contains name', 'false'),
    ("memory unknown name accepted", "let some a := parts.lookup a | throw s!\"unknown part '{a}'\"", "let a := (parts.lookup a).getD ⟨0#5, 0#32, 1, .read⟩"),
    ('memory multipleOf three accepted', '(List.range 32).any (fun i => n == 2 ^ i)', '(List.range 32).any (fun i => n == 2 ^ i) || n == 3'),
    ('memory zero size accepted', 'size > 0 && size ≤ 2 ^ 32', 'size ≤ 2 ^ 32'),
    ('format one accepts memory', 'if format == 2 then ["memory"] else []', '["memory"]'),
    ('render memory omitted', 'list memory},\\n" else', 'list []},\\n" else'),
    ('render offset omitted', '{p.offset.toInt}{holds}', '{p.offset.toInt * 0}{holds}'),
    ('render apart names wrong part', '{quote (partName b)}', '{quote (partName a)}'),
    ('arm halfword byte order', 'bytes[2 * i + 1]!.toBitVec ++ bytes[2 * i]!.toBitVec',
     'bytes[2 * i]!.toBitVec ++ bytes[2 * i + 1]!.toBitVec'),
    ('compressed halves of a word swapped', '.word (high ++ low)', '.word (low ++ high)'),
    ('compressed size bits ignored in a word', 'unless isLong (w.setWidth 16) do', 'unless true do'),
    ('compressed size bits ignored in a halfword', 'if isLong h then throw', 'if false then throw'),
    ('compressed cut word is dropped', '| [] => .error "the code ends', '| [] => if true then .ok [] else .error "the code ends'),
    ('rv32i reads halfwords', 'let compressed := processor == .str "rv32ic" ||', 'let compressed := true ||'),
    ('rv32imc reads no halfwords', 'let compressed := processor == .str "rv32ic" || processor == .str "rv32imc"',
     'let compressed := processor == .str "rv32ic"'),
    ('rv32ic is written as rv32i', '(c.left ++ c.right).any (·.size == 2)', '(c.left ++ c.right).any (·.size == 3)'),
    ('arm flag N and V mixed', '| "N" => .ok .n', '| "N" => .ok .v'),
    ('arm bit index too high', '⟨index, h⟩ (← bitValue v)', '⟨(index + 1) % 32, Nat.mod_lt _ (by decide)⟩ (← bitValue v)'),
    ('arm silently assumes lr', 'assume, mayDiffer := mayDiffer.flatten, compareFlags',
     'assume := .bit ⟨14, by decide⟩ ⟨0, by decide⟩ true :: assume, mayDiffer := mayDiffer.flatten, compareFlags'),
    ('arm ignores compareFlags', 'assume, mayDiffer := mayDiffer.flatten, compareFlags',
     'assume, mayDiffer := mayDiffer.flatten, compareFlags := false'),
    ('rv32i may multiply', 'let multiplies := processor == .str "rv32im" ||',
     'let multiplies := processor == .str "rv32im" || processor == .str "rv32i" ||'),
    ('rv32ic may multiply', 'let multiplies := processor == .str "rv32im" ||',
     'let multiplies := processor == .str "rv32im" || processor == .str "rv32ic" ||'),
    ('rv32imc may not multiply', 'let multiplies := processor == .str "rv32im" || processor == .str "rv32imc"',
     'let multiplies := processor == .str "rv32im"'),
    ('refused claim names the wrong processor', 'if compressed then ("rv32ic", "rv32imc") else',
     'if !compressed then ("rv32ic", "rv32imc") else'),
    ('rv32i may multiply on the right', 'code, {it.toHex}"\n  on "left" c.left <|> on "right" c.right',
     'code, {it.toHex}"\n  on "left" c.left'),
    ('rv32im is written as rv32i', '(firstM c).isSome then "m"', '(firstM c).isSome then ""'),
    ('calls returns false check left out',
     '  unless f.returns do throw',
     '  unless true do throw'),
    ('calls left and right pieces swapped',
     'left := ← ExceptT.adapt ("left: " ++ ·) (pieces compressed dir (← need "left"))',
     'left := ← ExceptT.adapt ("left: " ++ ·) (pieces compressed dir (← need "right"))'),
    ('calls mayRead ignored',
     'mayRead := ← optional "mayRead" [] several',
     'mayRead := []'),
    ('calls end of piece off by one byte',
     'at_.toNat < pieceEnd p',
     'at_.toNat ≤ pieceEnd p'),
    ('calls end of piece counts instructions',
     'p.start.toNat + (p.code.map (·.size)).sum',
     'p.start.toNat + p.code.length'),
    ('calls overlap check left out',
     'if p.start.toNat < pieceEnd q && q.start.toNat < pieceEnd p then',
     'if false then'),
    ('calls duplicate right address not checked',
     'if h.right == g.right then',
     'if false then'),
    ('calls fill read as write',
     '| "fill" => .ok .fill',
     '| "fill" => .ok .write'),
    ('calls offset dropped for function memory',
     '⟨reg, offset, size, use⟩\n    assume',
     '⟨reg, 0, size, use⟩\n    assume'),
    ('calls unknown keys of a piece allowed',
     'object ["at", "code"] item',
     'object ["at", "code", "size"] item'),
    ('calls compared function begins inside of a piece',
     'unless c.right.any (·.start == f.right)',
     'unless c.right.any (·.start ≤ f.right)'),
    ('calls loadAny takes the calls claim as plain',
     '| .calls claim refused => return { claim := .calls claim, refused }',
     '| .calls c refused => return { claim := .rv32 { left := c.left.flatMap (·.code), '
     'right := c.right.flatMap (·.code), assume := [], mayDiffer := [] }, refused }'),
    ('calls pieces need no alignment',
     'aligned compressed "at: the address" p.start', 'pure ()'),
    ('calls named functions need no alignment',
     'aligned compressed "left: the address" g.left\n      aligned compressed "right: the address" g.right', 'pure ()'),
    ('arm align accepted for RISC-V', 'if (j.getObjVal? "align").isOk then', 'if false then'),
    ('arm align read as absent', '| .ok 4 => pure true', '| .ok 4 => pure false'),
    ('arm align takes any number', '| .ok 4 => pure true', '| .ok _ => pure true'),
    ('arm align takes two', '| .ok 4 => pure true', '| .ok 2 => pure true\n      | .ok 4 => pure true'),
    ('arm align not written', '(if c.align then ",\\n  \\"align\\": 4\\n" else "\\n")', '"\\n"'),
    ('arm align always written', '(if c.align then ",\\n  \\"align\\": 4\\n" else "\\n")', '",\\n  \\"align\\": 4\\n"'),
    ('holds byte order reversed', "w.extractLsb' (8 * i) 8", "w.extractLsb' (24 - 8 * i) 8"),
    ('holds length not checked', 'if bytes.length != p.size then', 'if false then'),
    ('holds whole words not checked', 'else if p.size % 4 != 0 then', 'else if false then'),
    ('holds offset dropped', '.ok ⟨p.reg, p.offset, bytes⟩', '.ok ⟨p.reg, 0, bytes⟩'),
    ('holds file read from the working folder', 'let read ← (IO.FS.readBinFile (dir / path))',
     'let read ← (IO.FS.readBinFile path)'),
    ('holds only the first part', 'let known ← p.holds.mapM', 'let known ← (p.holds.take 1).mapM'),
    ('holds in calls dropped', 'if holds.isSome then throw', 'if false then throw'),
    ('render holds byte order reversed', '("0x" ++ (byte 3 ++ byte 2 ++ byte 1 ++ byte 0)',
     '("0x" ++ (byte 0 ++ byte 1 ++ byte 2 ++ byte 3)'),
    ('variable left and right exchanged',
     'left := ← need "left" (text number)\n    right := ← need "right" (text number)\n    size',
     'left := ← need "right" (text number)\n    right := ← need "left" (text number)\n    size'),
    ('constant variable read as data', '| "constant" => .ok .constant', '| "constant" => .ok .data'),
    ('address arguments read into the results', 'optional "addressResults" [] several',
     'optional "addressArgs" [] several'),
    ('value of gp left out', '(get "gp").elim (.ok none) fun x => within "gp" (some <$> globalPointers x)',
     '.ok none'),
    ('shared bytes checked on the left only', '[("left", x.left, y.left), ("right", x.right, y.right)]',
     '[("left", x.left, y.left)]'),
    ('variable one byte too small', 'then .ok n else .error count', 'then .ok (n - 1) else .error count'),
]

BUILDS_FILE = Path('Matchmark/Builds.lean')
BUILDS_MISTAKES = [
    ('rules add to those of all', '⟨own.mayDiffer <|> all.mayDiffer,',
     '⟨(match own.mayDiffer, all.mayDiffer with\n  | some (.arr a), some (.arr b) => some (.arr (b ++ a))\n'
     '  | a, b => a <|> b),'),
    ('rules of all win', 'own.assume <|> all.assume', 'all.assume <|> own.assume'),
    ('rules drop a field of all', 'own.memory <|> all.memory', 'own.memory'),
    ('rules ignore an unknown name', 'unless names.contains name do', 'unless true do'),
    ('rules of all unchecked', 'discard all.parts', 'pure ()'),
    ('rules of a function unchecked', 'match merged.parts with', 'match (.ok () : Except String Unit) with'),
    ('rules skip unnamed functions', '.getD rules.all', '.getD {}'),
    ('rules keep the old format', 'result := result.setObjVal! "format"', 'let _ := result.setObjVal! "format"'),
    ('rules leave out a condition', '(if f.assume.isSome || !frame.isEmpty then ["assume"] else [])', '[]'),
    ('rules rename the processor', 'result := result.setObjVal! "format"',
     'result := (result.setObjVal! "processor" ((written.getObjVal? "processor").toOption.getD "")).setObjVal! "format"'),
    ('added memory drops the frame', 'memory := frame ++ parts.memory', 'memory := parts.memory'),
    ('added memory puts the frame last', 'memory := frame ++ parts.memory', 'memory := parts.memory ++ frame'),
    ('added memory drops the condition on sp', 'let ofFrame := standard.assume ++', 'let ofFrame := [] ++'),
    ('added memory may share bytes with the frame', '.map (.apart stack)', '.map (fun _ => .multipleOf stack.reg 1)'),
    ('added memory at sp is apart from the frame', '(parts.memory.filter (·.reg != 2#5))', 'parts.memory'),
    ('added memory loses the conditions of the rules', 'if f.assume.isNone then assume := standard.assume',
     'assume := standard.assume'),
    ('added memory of all wins', 'own.addMemory <|> all.addMemory', 'all.addMemory <|> own.addMemory'),
    ('added memory takes holds', 'if holds.isSome then throw', 'if false && holds.isSome then throw'),
    ('added memory takes a name twice', 'if (replaced ++ added.take i).any', 'if (added.take 0).any'),
]

ELF_CLAIM = Path('Matchmark/ElfClaim.lean')
# Mistakes in how functions with calls are read from compiled files. The Elf and builds groups run for each of them.
ELF_MISTAKES = [
    ('call claims name a register as read that one file does not read', ELF_CLAIM,
     'one.live.read &&& two.live.read &&& argumentRegs', '(one.live.read ||| two.live.read) &&& argumentRegs'),
    ('call claims count a saved register as an argument', ELF_CLAIM, 'RegSet.of [b.toNat] else 0', '0 else 0'),
    ('call claims pass addresses in the stack', ELF_CLAIM,
     'let anywhere := left.stackAddresses x ||| right.stackAddresses y', 'let anywhere : RegSet := 0'),
    ('call claims forget the result of a last jump', ELF_CLAIM, '| none => { returned := resultRegs }', '| none => {}'),
    ('call claims forget a result that is handed on', ELF_CLAIM,
     '||| (later.returned &&& wanted[address]?.getD 0)) &&& resultRegs', ') &&& resultRegs'),
    ('call claims forget arguments on the stack', ELF_CLAIM, 'memory := stackParts (one.words ++ two.words)',
     'memory := []'),
    ('call claims leave out the frame of the caller', ELF_CLAIM, 'max most (depth + need address)',
     'max most (need address)'),
    ('call claims take the stack of the left side', ELF_CLAIM, 'stack := max stackA stackB }', 'stack := stackA }'),
    ('call claims leave out cold parts', ELF_CLAIM, '!taken.contains s.address &&', 'false && !taken.contains s.address &&'),
    ('call claims accept a call to no function', ELF_CLAIM, 'let some (from_, to) := f.body.astray.head? then',
     'let some (from_, to) := (f.body.astray.take 0).head? then'),
    ('a frame does not follow copies of sp', ELF_CLAIM,
     'if a == 0#5 then get b else if b == 0#5 then get a else none', 'none'),
    ('builds take calls to other functions as the same', BUILDS_FILE, '!= some y then .other else', '!= some y then .same else'),
    ('builds take calls to unlisted functions as the same', BUILDS_FILE, 'if isListed name then .same else .nowhere',
     '.same'),
    ('builds take any place inside of a function as the same', BUILDS_FILE, ' && x - a.address + b.address == y', ''),
    ('builds take jumps to functions as different', BUILDS_FILE, 'let isInside := kind.isSome &&',
     'let isInside := kind.isSome ||'),
    ('builds take any part with the name for a split-off one', ELF_CLAIM, 'own.contains from_.address ||', 'true ||'),
    ('builds do not count a changed part for its function', BUILDS_FILE,
     '| .changed | .onlyOld | .onlyNew => if state matches .same | .uncovered _ then .changed else state',
     '| .changed | .onlyOld | .onlyNew => state'),
    ('builds look for the function of a part in one file', BUILDS_FILE,
     'if ownersL[name]? == ownersR[name]? then ownersL[name]? else none', 'ownersL[name]?'),
    ('rules leave the results of a function with calls', BUILDS_FILE, 'if f.mayDiffer.isNone then return',
     'if true then return'),
    ('rules let a kept register differ', BUILDS_FILE, '!Elf.changedByCalls.has r.toNat then', 'false then'),
    ('rules for a function with calls keep its memory', BUILDS_FILE,
     '(if f.memory.isSome then [] else claim.function.memory)', 'claim.function.memory'),
    ('rules for a function with calls drop its conditions', BUILDS_FILE, 'assume := parts.assume.map',
     'assume := (parts.assume.take 0).map'),
    ('call claims leave out an argument that a rule returns', ELF_CLAIM,
     ' ||| RegSet.without returned resultRegs', ''),
]

PROJECT = Path('Matchmark/Trusted/Project.lean')
CERTIFICATE = Path('Matchmark/Certificate.lean')
CLI = Path('Matchmark/Cli.lean')
# Mistakes in what the judge gets for a claim with calls, and in certificates of such claims. The judge-calls
# and claim files groups run for each of them.
CALLS_MISTAKES = [
    ('calls statement leaves out the stack', CHALLENGE, 'assume := {list cond f.assume}, stack := {f.stack}, ',
     'assume := {list cond f.assume}, '),
    ('calls statement exchanges left and right', CHALLENGE,
     's!"  left := {list piece c.left}\\n"',
     's!"  left := {list piece c.right}\\n"'),
    ('calls statement cuts the list of calls short', CHALLENGE, '{list function c.calls}',
     '{list function (c.calls.take 1)}'),
    ('calls statement does not escape a quote', CHALLENGE, 'then "\\\\" ++ c.toString', 'then c.toString'),
    ('calls statement escapes with three digits', CHALLENGE, '(n + 0x10000)).drop 1', '(n + 0x10000)).drop 2'),
    ('calls statement says that every function returns', CHALLENGE, 'returns := {f.returns} }',
     'returns := true }'),
    ('calls statement writes fill as write', CHALLENGE, '| .fill => ".fill"', '| .fill => ".write"'),
    ('calls statement leaves out the offset of memory', CHALLENGE,
     's!", {word p.offset}, {p.size}, {use p.use}⟩"', 's!", 0#32, {p.size}, {use p.use}⟩"'),
    ('calls statement leaves out conditions', CHALLENGE, 'assume := {list cond f.assume}', 'assume := []'),
    ('calls statement writes mayRead as args', CHALLENGE, 'mayRead := {list reg f.mayRead}',
     'mayRead := {list reg f.args}'),
    ('calls definitions left out of the judge', PROJECT, '  ("Matchmark/Trusted/Calls.lean", include_str "Calls.lean"),\n',
     ''),
    ('calls claim file does not escape a name', CLAIM_FILE, 's!"\\{\\"name\\": {quote f.name}, ',
     's!"\\{\\"name\\": \\"{f.name}\\", '),
    ('calls claim file says that every function returns', CLAIM_FILE, '\\"returns\\": {f.returns}{more number}}"',
     '\\"returns\\": true{more number}}"'),
    ('calls claim file exchanges left and right', CLAIM_FILE,
     's!"  \\"left\\": {pieces c.left},\\n"', 's!"  \\"left\\": {pieces c.right},\\n"'),
    ('calls certificate takes an input', CERTIFICATE, '| .ok _, .calls _ => throw "a claim with calls has no input"',
     '| .ok _, .calls _ => pure (none, none)'),
    ('calls claim not compared on recheck', CLI,
     'if ClaimFile.renderAny claim != ClaimFile.renderAny c.claim then', 'if false then'),
]


ROUND = Path('Matchmark/Prove/Sat/Round.lean')
STORES = Path('Matchmark/Prove/Sat/Stores.lean')
STEP = "    | _ => (s.step code at' emptyLayout order).map (·, seen)"
# The problems for the solver have lemmas that say what a contradiction means. A lemma has to fail for each mistake.
ROUND_MISTAKES = [
    ('round starts from the registers of the input', ROUND,
     'Paths.legs c.left c.memory leftHead limit st.leftRounds (Rows.of lzs)',
     'Paths.legs c.left c.memory leftHead limit st.leftRounds base'),
    ('round leaves out a side of a branch', ROUND, STEP,
     "    | _ => (s.step code at' emptyLayout order).map fun s => ({ s with places := s.places.take 1 }, seen)"),
    ('round forgets a store', ROUND, '{ seen with writes := ⟨there, a, p.row rs2.toNat, op⟩ :: seen.writes }', 'seen'),
    ('round stores the address', ROUND, '⟨there, a, p.row rs2.toNat, op⟩', '⟨there, a, p.row rs1.toNat, op⟩'),
    ('round stores in runs that are not there', ROUND, '⟨there, a, p.row rs2.toNat, op⟩',
     '⟨hit, a, p.row rs2.toNat, op⟩'),
    ('runs that are elsewhere miss a store', ROUND, 'let (others, s) := s.unless there rest', 'let others := rest'),
    ('round allows a store where the claim says read', ROUND, '(memory.filter (·.access != .read))', 'memory'),
    ('a load takes what was there before a store', ROUND, '(s.behindAll row a op.size w seen.writes)',
     '(s.behindAll row a op.size w [])'),
    ('the right side starts behind the stores of the left', ROUND, '(Rows.of rzs) seenL.again s with',
     '(Rows.of rzs) seenL s with'),
    ('the words of the input are those in memory now', ROUND,
     '{ reads := bif st.sameMemory then [] else counts.reads } s with', '{ reads := counts.reads } s with'),
    ('a statement about the memory of the input may store', ROUND,
     'bif st.sameMemory || (legs.leftWrites.isEmpty && legs.rightWrites.isEmpty) then', 'bif true then'),
    ('round compares the memory of one side', ROUND, '(s.memories base legs.leftWrites legs.rightWrites)',
     '(s.memories base legs.leftWrites legs.leftWrites)'),
    ('finish leaves out memory', ROUND, 'compare 33 (counts c [])', 'compare 32 (counts c [])'),
    ('round has no rounds left', ROUND, '((s.knowing below 1#32).multiple', '((s.knowing below 0#32).multiple'),
    ('round allows every load', ROUND, 'let (miss, s) := s.both p.guard hit.flip\n          some ((s.leave',
     'let (miss, s) := s.both p.guard (never p.row)\n          some ((s.leave'),
    ('a load of another size gets the number stored', STORES, 'bif x.op.size.beq size then', 'bif true then'),
    ('a load gets a store that did not happen', STORES, 'let (near, s) := s.both x.on ⟨far, 0, false⟩',
     'let near : Lit := ⟨far, 0, false⟩'),
    ('a store beside a load is far from it', STORES, '.sltu e (.ofNat 32 (2 ^ 32 + 1 - x',
     '.sltu e (.ofNat 32 (2 ^ 32 + 2 - x'),
    ('parts that touch are not apart', STORES, '.sltu e (.ofNat 32 (2 ^ 32 + 1 - a',
     '.sltu e (.ofNat 32 (2 ^ 32 - a'),
    ('parts are apart without room for the first', STORES, '.add d (0#32 - .ofNat 32 a.size)',
     '.add d (0#32 - .ofNat 32 b.size)'),
    ('parts without bytes are apart from others', STORES, 'bif Nat.blt 0 a.size && Nat.blt 0 b.size &&',
     'bif Nat.ble 0 a.size && Nat.ble 0 b.size &&'),
    ('a byte stored is not cut to a byte', STORES, '| .byte => s.calcImm base .and x.number 0xff#32',
     '| .byte => some (x.number, s)'),
    ('bytes of a number the wrong way round', STORES, '(s.calc base .srl x.number shift)',
     '(s.calc base .sll x.number shift)'),
    ('memory differs before the stores', STORES, '(s.byteBehind base z before right)', '(s.byteBehind base z x right)'),
]

def run_rounds(selected):
    """Compile the lemmas about two loops in step after each mistake. The mistake itself has to compile."""
    originals = {path: (ROOT / path).read_text() for path in (ROUND, STORES)}
    command = ['lake', 'build', 'Matchmark.Prove.Sat.Round']
    with tempfile.TemporaryDirectory(prefix='matchmark-round-mistakes-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        baseline = subprocess.run(command, cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  timeout=3600)
        if baseline.returncode:
            raise RuntimeError('baseline build failed:\n' + baseline.stdout)
        missed = []
        for name, path, old, new in selected:
            if originals[path].count(old) != 1:
                raise RuntimeError(f'{name}: expected exactly one matching place')
            for original_path, original in originals.items():
                (folder / original_path).write_text(original)
            text = originals[path].replace(old, new, 1)
            (folder / path).write_text(text)
            build = subprocess.run(command, cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   timeout=3600)
            starts = [(number, *found.groups()) for number, line in enumerate(text.splitlines(), 1)
                      if (found := re.match(r'(theorem|def|structure|inductive) (\S+)', line))]
            noticed = []
            for line in re.findall(rf'error: {re.escape(str(path))}:(\d+):', build.stdout):
                _, kind, where = [start for start in starts if start[0] <= int(line)][-1]
                if kind != 'theorem':
                    raise RuntimeError(f'{name}: the mistake does not compile\n{build.stdout}')
                if where not in noticed:
                    noticed.append(where)
            if build.returncode and not noticed:
                raise RuntimeError(f'{name}: build failed, not counted as noticed\n{build.stdout}')
            if noticed:
                print(f"{name}: noticed by {', '.join(noticed[:3])}", flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return 1 if missed else 0


def run(command, cwd):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=300)

def prepare(folder):
    # the claim file tests also load the claims of the examples
    for path in ('Matchmark', 'Tests', 'examples'):
        shutil.copytree(ROOT / path, folder / path)
    for path in ('lakefile.toml', 'lean-toolchain'):
        shutil.copy2(ROOT / path, folder / path)
    (folder / 'PlantCheck.lean').write_text('''import Tests.ModelCheck
import Tests.Memory
open Tests Tests.ModelCheck
def main : IO UInt32 := do
  let decode ← file "Tests/data/decode.txt" 28488 checkDecode
  let halves ← halvesFile
  let halfRuns ← halfRunsFile
  let halfMemory ← halfMemoryFile
  let halfBranch ← halfBranchFile
  let execute ← file "Tests/data/execute.txt" 6688 checkExecute
  let sail ← file "Tests/data/execute-sail.txt" 6688 checkExecute
  let branch ← branchFile
  let memory ← memoryFile
  if !decode.failures.isEmpty then IO.println "NOTICED: objdump comparison"
  if !halves.failures.isEmpty then IO.println "NOTICED: objdump comparison of halfwords"
  if !halfRuns.failures.isEmpty then IO.println "NOTICED: QEMU comparison of halfwords"
  if !halfMemory.failures.isEmpty then IO.println "NOTICED: QEMU comparison of compressed memory"
  if !halfBranch.failures.isEmpty then IO.println "NOTICED: QEMU comparison of branches in mixed code"
  if !execute.failures.isEmpty then IO.println "NOTICED: QEMU comparison"
  if !sail.failures.isEmpty then IO.println "NOTICED: Sail comparison"
  if !branch.failures.isEmpty then IO.println "NOTICED: branch QEMU comparison"
  if !memory.failures.isEmpty then IO.println "NOTICED: memory QEMU comparison"
  if !direct.failures.isEmpty || !multiplyAndDivide.failures.isEmpty then IO.println "NOTICED: direct model test"
  if !Tests.Memory.checks.failures.isEmpty then IO.println "NOTICED: direct memory test"
  IO.println "CHECK COMPLETED"
  return 0
''')

def run_arm(selected):
    """Compile the trusted mutation first; only failures in checks count as noticed."""
    with tempfile.TemporaryDirectory(prefix='matchmark-arm-mistakes-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        fixture = (ROOT / 'Tests/Judge.lean').read_text().split('def armFixture :', 1)[1].split('/-- A report', 1)[0]
        (folder / 'ArmPlant.lean').write_text("""import Matchmark.Trusted.Challenge
open Matchmark
def armFixture :""" + fixture + """
def main : IO Unit := do
  for (file, c) in [("RoundTrip.lean", armFixture), ("RoundTripAligned.lean", { armFixture with align := true })] do
    IO.FS.writeFile file (Challenge.armHeader c ++
      "example : claim = (" ++ (reprStr c).replace "\\n" " " ++ " : Claim) := by decide\n")
""")
        originals = {path: (ROOT / path).read_text() for path in (ARM, CHALLENGE)}
        def build():
            return run(['lake', 'build', 'Matchmark.Trusted.Challenge'], folder)
        def check():
            direct = run(['lake', 'env', 'lean', 'Tests/ArmClaim.lean'], folder)
            generated = run(['lake', 'env', 'lean', '--run', 'ArmPlant.lean'], folder)
            if generated.returncode:
                raise RuntimeError('round-trip generator failed:\n' + generated.stdout)
            roundtrip = run(['lake', 'env', 'lean', 'RoundTrip.lean'], folder)
            if not roundtrip.returncode:
                roundtrip = run(['lake', 'env', 'lean', 'RoundTripAligned.lean'], folder)
            return direct, roundtrip
        baseline = build()
        if baseline.returncode:
            print('baseline build failed:\n' + baseline.stdout, file=sys.stderr)
            return 2
        baseline_checks = check()
        if any(result.returncode for result in baseline_checks):
            print('baseline checks failed:\n' + ''.join(r.stdout for r in baseline_checks), file=sys.stderr)
            return 2
        missed = []
        for name, path, old, new in selected:
            for original_path, original in originals.items():
                (folder / original_path).write_text(original)
            source = originals[path]
            if source.count(old) != 1:
                print(f'{name}: expected exactly one matching place', file=sys.stderr)
                return 2
            source = source.replace(old, new, 1)
            # This theorem relies on the very condition, or the very agreement between the two
            # statements, deliberately removed here. It is not used by the checks, so remove it
            # to test the altered definition.
            if name in ('arm different ignores conditions', 'arm equivalent ignores align',
                        'arm different ignores align'):
                start = source.index('theorem Claim.not_different_of_equivalent')
                source = source[:start] + 'end Matchmark.Armv6M\n'
            (folder / path).write_text(source)
            compiled = build()
            if compiled.returncode:
                print(f'{name}: trusted build failed, not counted as noticed\n{compiled.stdout}', file=sys.stderr)
                return 2
            direct, roundtrip = check()
            if direct.returncode or roundtrip.returncode:
                print(f"{name}: noticed by {'claim checks' if direct.returncode else 'claim round trip'}", flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return 1 if missed else 0

def run_memory_claim(selected):
    """Build trusted definitions first; only an independent check can notice a mistake."""
    with tempfile.TemporaryDirectory(prefix='matchmark-memory-claim-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        originals = {path: (ROOT / path).read_text() for path in (CLAIM, CHALLENGE)}
        baseline = run(['lake', 'build', 'Tests.NoVerdict', 'Matchmark.Trusted.Challenge'], folder)
        if baseline.returncode:
            print('baseline build failed:\n' + baseline.stdout, file=sys.stderr)
            return 2
        baseline = run(['lake', 'env', 'lean', 'Tests/Claim.lean'], folder)
        if baseline.returncode:
            print('baseline checks failed:\n' + baseline.stdout, file=sys.stderr)
            return 2
        missed = []
        for name, path, old, new in selected:
            for original_path, original in originals.items():
                (folder / original_path).write_text(original)
            source = originals[path]
            count = 2 if name == 'claim uses end registers' else 1
            if source.count(old) != count:
                raise RuntimeError(f'{name}: expected {count} matching places')
            source = source.replace(old, new, count)
            if name == 'claim uses end registers':
                # The uniqueness proof itself relies on both runs using the same regions.
                source = source[:source.index('/-- No claim can get both verdicts. -/')] + 'end Matchmark\n'
            (folder / path).write_text(source)
            compiled = run(['lake', 'build', 'Matchmark.Trusted.Challenge'], folder)
            if compiled.returncode:
                print(f'{name}: trusted build failed, not counted as noticed\n{compiled.stdout}', file=sys.stderr)
                return 2
            check = run(['lake', 'env', 'lean', 'Tests/Claim.lean'], folder)
            if check.returncode:
                print(f'{name}: noticed by Tests/Claim.lean', flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return 1 if missed else 0

def run_file(selected):
    with tempfile.TemporaryDirectory(prefix='matchmark-claim-mistakes-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        (folder / 'ClaimPlant.lean').write_text("""import Tests.ClaimFile
open Tests
def main : IO UInt32 := do
  let result ← Tests.ClaimFile.suite.run ()
  if result.failures.isEmpty then return 0
  IO.println (String.intercalate "\\n" result.failures)
  return 1
""")
        source = (ROOT / CLAIM_FILE).read_text()
        def check():
            built = run(['lake', 'build', 'Tests.ClaimFile'], folder)
            if built.returncode:
                raise RuntimeError('claim build failed, not counted as noticed:\n' + built.stdout)
            return run(['lake', 'env', 'lean', '--run', 'ClaimPlant.lean'], folder)
        if check().returncode:
            raise RuntimeError('baseline claim checks failed')
        missed = []
        for name, old, new in selected:
            if source.count(old) != 1:
                raise RuntimeError(f'{name}: expected exactly one matching place')
            (folder / CLAIM_FILE).write_text(source.replace(old, new, 1))
            if check().returncode:
                print(f'{name}: noticed by claim checks', flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        return 1 if missed else 0

def run_builds(selected):
    """Check a build comparison, and what is read from compiled files, with the groups for that."""
    with tempfile.TemporaryDirectory(prefix='matchmark-builds-mistakes-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        (folder / 'BuildsPlant.lean').write_text("""import Tests.Builds
import Tests.Elf
def main : IO UInt32 := do
  let failures := (← Tests.Builds.suite.run ()).failures ++ (← Tests.Elf.suite.run ()).failures
  if failures.isEmpty then return 0
  IO.println (String.intercalate "\\n" failures)
  return 1
""")
        def check():
            built = run(['lake', 'build', 'Tests.Builds', 'Tests.Elf'], folder)
            if built.returncode:
                raise RuntimeError('builds build failed, not counted as noticed:\n' + built.stdout)
            return run(['lake', 'env', 'lean', '--run', 'BuildsPlant.lean'], folder)
        if check().returncode:
            raise RuntimeError('baseline builds checks failed')
        missed = []
        for name, path, old, new in selected:
            source = (ROOT / path).read_text()
            if source.count(old) != 1:
                raise RuntimeError(f'{name}: expected exactly one matching place')
            (folder / path).write_text(source.replace(old, new, 1))
            result = check()
            (folder / path).write_text(source)
            if result.returncode:
                print(f'{name}: noticed by builds checks', flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        return 1 if missed else 0


def run_calls(selected):
    """Run the groups about claims with calls after each mistake. Each run compiles Matchmark's lemmas again."""
    with tempfile.TemporaryDirectory(prefix='matchmark-calls-mistakes-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        (folder / 'CallsPlant.lean').write_text('''import Tests.JudgeCalls
import Tests.ClaimFile
def main : IO Unit := do
  let judged ← Tests.JudgeCalls.suite.run ()
  let files ← Tests.ClaimFile.suite.run ()
  for failure in judged.failures do IO.println s!"NOTICED: judge-calls: {(failure.splitOn "\\n").head!}"
  for failure in files.failures do IO.println s!"NOTICED: claim files: {(failure.splitOn "\\n").head!}"
  IO.println "CHECK COMPLETED"
''')
        paths = {path for _, path, _, _ in selected}
        originals = {path: (ROOT / path).read_text() for path in paths}
        def check():
            built = subprocess.run(['lake', 'build', 'Tests.JudgeCalls', 'Tests.ClaimFile'], cwd=folder, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=3600)
            if built.returncode:
                raise RuntimeError('build failed, not counted as noticed:\n' + built.stdout)
            result = subprocess.run(['lake', 'env', 'lean', '--run', 'CallsPlant.lean'], cwd=folder, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=3600)
            if result.returncode or 'CHECK COMPLETED' not in result.stdout:
                raise RuntimeError('the checks failed to run:\n' + result.stdout)
            return [line.removeprefix('NOTICED: ') for line in result.stdout.splitlines()
                    if line.startswith('NOTICED: ')]
        if check():
            raise RuntimeError('baseline checks about calls failed')
        missed = []
        for name, path, old, new in selected:
            for original_path, original in originals.items():
                (folder / original_path).write_text(original)
            if originals[path].count(old) != 1:
                raise RuntimeError(f'{name}: expected exactly one matching place')
            (folder / path).write_text(originals[path].replace(old, new, 1))
            noticed = check()
            if noticed:
                print(f"{name}: noticed by {'; '.join(noticed[:3])}", flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return 1 if missed else 0


def run_arm_model(selected):
    """Check Arm decoding and execution separately after a successful build."""
    with tempfile.TemporaryDirectory(prefix='matchmark-arm-model-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        (folder / 'ArmModelPlant.lean').write_text('''import Tests.ArmDecode
import Tests.ArmModelCheck
import Tests.ArmStep
def main : IO Unit := do
  let decode ← Tests.ArmDecode.suite.run ()
  let execute ← Tests.ArmModelCheck.suite.run ()
  let steps ← Tests.ArmStep.suite.run ()
  if !decode.failures.isEmpty then IO.println "NOTICED: objdump comparison"
  if !execute.failures.isEmpty then IO.println "NOTICED: QEMU comparison"
  if !steps.failures.isEmpty then IO.println "NOTICED: direct steps"
  IO.println "CHECK COMPLETED"
''')
        source = (ROOT / ARM_MODEL).read_text()
        def check():
            build = run(['lake', 'build', 'Tests.ArmDecode', 'Tests.ArmModelCheck', 'Tests.ArmStep'], folder)
            if build.returncode:
                raise RuntimeError('Arm model build failed, not counted as noticed:\n' + build.stdout)
            result = run(['lake', 'env', 'lean', '--run', 'ArmModelPlant.lean'], folder)
            if result.returncode or 'CHECK COMPLETED' not in result.stdout:
                raise RuntimeError('Arm comparison failed to run:\n' + result.stdout)
            return [line.removeprefix('NOTICED: ') for line in result.stdout.splitlines()
                    if line.startswith('NOTICED: ')]
        if check():
            raise RuntimeError('baseline Arm comparison failed')
        missed = []
        for name, old, new in selected:
            if source.count(old) != 1:
                raise RuntimeError(f'{name}: expected exactly one matching place')
            (folder / ARM_MODEL).write_text(source.replace(old, new, 1))
            noticed = check()
            if noticed:
                print(f"{name}: noticed by {', '.join(noticed)}", flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return 1 if missed else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', action='append', help='run the named mistake (repeatable)')
    args = parser.parse_args()
    known = {m[0] for group in (MISTAKES, ARM_MISTAKES, FILE_MISTAKES, MEMORY_CLAIM_MISTAKES, ARM_MODEL_MISTAKES,
                                BUILDS_MISTAKES, ELF_MISTAKES, CALLS_MISTAKES, ROUND_MISTAKES) for m in group}
    if args.only and not set(args.only) <= known:
        parser.error('unknown or empty selection')
    arm_selected = [m for m in ARM_MISTAKES if not args.only or m[0] in args.only]
    selected = [m for m in MISTAKES if not args.only or m[0] in args.only]
    file_selected = [m for m in FILE_MISTAKES if not args.only or m[0] in args.only]
    memory_selected = [m for m in MEMORY_CLAIM_MISTAKES if not args.only or m[0] in args.only]
    arm_model_selected = [m for m in ARM_MODEL_MISTAKES if not args.only or m[0] in args.only]
    calls_selected = [m for m in CALLS_MISTAKES if not args.only or m[0] in args.only]
    try:
        arm_model_result = run_arm_model(arm_model_selected) if arm_model_selected else 0
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        print(str(error), file=sys.stderr)
        arm_model_result = 2
    builds = [(name, BUILDS_FILE, old, new) for name, old, new in BUILDS_MISTAKES] + ELF_MISTAKES
    builds_selected = [m for m in builds if not args.only or m[0] in args.only]
    builds_result = run_builds(builds_selected) if builds_selected else 0
    memory_result = run_memory_claim(memory_selected) if memory_selected else 0
    file_result = run_file(file_selected) if file_selected else 0
    arm_result = run_arm(arm_selected) if arm_selected else 0
    try:
        calls_result = run_calls(calls_selected) if calls_selected else 0
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        print(str(error), file=sys.stderr)
        calls_result = 2
    rounds_selected = [m for m in ROUND_MISTAKES if not args.only or m[0] in args.only]
    try:
        rounds_result = run_rounds(rounds_selected) if rounds_selected else 0
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        print(str(error), file=sys.stderr)
        rounds_result = 2
    other_result = max(memory_result, arm_result, file_result, arm_model_result, builds_result, calls_result,
                       rounds_result)
    if other_result == 2 or not selected:
        return other_result
    source = (ROOT / MODEL).read_text()
    with tempfile.TemporaryDirectory(prefix='matchmark-mistakes-') as tmp:
        folder = Path(tmp)
        prepare(folder)
        baseline = run(['lake', 'build', 'Tests.ModelCheck', 'Tests.Memory'], folder)
        if baseline.returncode:
            print('baseline build failed:\n' + baseline.stdout, file=sys.stderr)
            return 2
        baseline = run(['lake', 'env', 'lean', '--run', 'PlantCheck.lean'], folder)
        if baseline.returncode or 'CHECK COMPLETED' not in baseline.stdout or 'NOTICED:' in baseline.stdout:
            print('baseline comparison failed:\n' + baseline.stdout, file=sys.stderr)
            return 2
        missed = []
        for name, old, new in selected:
            if source.count(old) != 1:
                print(f'{name}: expected exactly one matching place', file=sys.stderr)
                return 2
            (folder / MODEL).write_text(source.replace(old, new, 1))
            build = run(['lake', 'build', 'Tests.ModelCheck', 'Tests.Memory'], folder)
            if build.returncode:
                print(f'{name}: build failed, not counted as noticed\n{build.stdout}', file=sys.stderr)
                return 2
            check = run(['lake', 'env', 'lean', '--run', 'PlantCheck.lean'], folder)
            if check.returncode or 'CHECK COMPLETED' not in check.stdout:
                print(f'{name}: comparison failed to run\n{check.stdout}', file=sys.stderr)
                return 2
            noticed = [line.removeprefix('NOTICED: ') for line in check.stdout.splitlines()
                       if line.startswith('NOTICED: ')]
            if noticed:
                print(f"{name}: noticed by {', '.join(noticed)}", flush=True)
            else:
                print(f'{name}: nobody noticed', flush=True)
                missed.append(name)
        print('Nobody noticed: ' + (', '.join(missed) if missed else 'none'))
        return max(1 if missed else 0, other_result)

if __name__ == '__main__':
    sys.exit(main())
