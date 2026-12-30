"""Checks for the independent Arm example interpreter (requires z3-solver)."""
import json
import itertools
import unittest
import subprocess
import sys
from pathlib import Path
import z3
import evidence
import exhaustive


class ArmEvidenceTest(unittest.TestCase):
    def run_arm(self, words, values, flags=(False, False, False, False)):
        regs = [evidence.num(v) for v in values] + [evidence.num(0)] * (14 - len(values)) + [evidence.num(1)]
        out, fs, returns, target = evidence.arm_execute(words + ['4770'], regs, list(map(z3.BoolVal, flags)))
        return ([z3.simplify(v).as_long() for v in out],
                [z3.is_true(z3.simplify(f)) for f in fs], z3.is_true(z3.simplify(returns)))

    def test_subtract_and_move_have_different_carry(self):
        _, subs, _ = self.run_arm(['1a00'], [42])
        _, mov, _ = self.run_arm(['2000'], [42])
        self.assertEqual(subs, [False, True, True, False])
        self.assertEqual(mov, [False, True, False, False])

    def test_constant_sums_and_reverse_subtraction(self):
        cases = [(['1cc8'], [0, 10], 13, [False, False, False, False]),
                 (['1ec8'], [0, 3], 0, [False, True, True, False]),
                 (['30ff'], [0x7fffff80], 0x8000007f, [True, False, False, True]),
                 (['38ff'], [255], 0, [False, True, True, False]),
                 (['4248'], [0, 1], 0xffffffff, [True, False, False, False])]
        for words, inputs, result, flags in cases:
            with self.subTest(words=words):
                regs, actual, returned = self.run_arm(words, inputs)
                self.assertEqual((regs[0], actual, returned), (result, flags, True))

    def test_sum_and_difference_with_carry(self):
        def signed(v):
            return v - (1 << 32) if v >> 31 else v
        values = [0, 1, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff]
        for x, y, c in itertools.product(values, values, (False, True)):
            for word in ('4148', '4188'):
                with self.subTest(word=word, x=x, y=y, c=c):
                    regs, flags, returned = self.run_arm([word], [x, y], (False, False, c, False))
                    other = y if word == '4148' else y ^ 0xffffffff
                    exact = signed(x) + signed(other) + c
                    value = (x + other + c) & 0xffffffff
                    self.assertEqual((regs[0], returned), (value, True))
                    self.assertEqual(flags, [bool(value >> 31), value == 0, x + other + c >= 1 << 32,
                                             not -(1 << 31) <= exact < 1 << 31])

    def test_extending_and_reversing_bytes(self):
        results = [('b208', 0x12348081, 0xffff8081), ('b208', 0xffff7f81, 0x00007f81),
                   ('b248', 0x12345680, 0xffffff80), ('b248', 0xffffff7f, 0x0000007f),
                   ('b288', 0x89abcdef, 0x0000cdef), ('b2c8', 0x89abcdef, 0x000000ef),
                   ('ba08', 0x01020384, 0x84030201), ('ba48', 0x01020384, 0x02018403),
                   ('bac8', 0x12340180, 0xffff8001), ('bac8', 0xffff8001, 0x00000180)]
        for word, value, result in results:
            for flags in ([False] * 4, [True] * 4):
                with self.subTest(word=word, value=value, flags=flags):
                    regs, actual, returned = self.run_arm([word], [0, value], flags)
                    self.assertEqual((regs[0], regs[1], actual, returned), (result, value, flags, True))

    def test_register_shift_at_and_above_32(self):
        for amount, value, carry in [(0, 0x80000001, True), (32, 0, True), (33, 0, False), (256, 0x80000001, True)]:
            regs, flags, returned = self.run_arm(['40c8'], [0x80000001, amount], (False, False, True, False))
            self.assertEqual((regs[0], flags[2], returned), (value, carry, True))

    def test_register_shifts_and_rotation(self):
        x = 0x80000001
        for amount in (0, 1, 31, 32, 33, 64, 255):
            for word in ('4088', '4108', '41c8'):
                with self.subTest(word=word, amount=amount):
                    regs, flags, returned = self.run_arm([word], [x, amount], (False, False, True, True))
                    if word == '4088':
                        value = (x << amount) & 0xffffffff
                        carry = bool((x >> (32 - amount)) & 1) if 0 < amount <= 32 else amount == 0
                    elif word == '4108':
                        value = ((x - (1 << 32)) >> amount) & 0xffffffff
                        carry = bool((x >> (min(amount, 32) - 1)) & 1) if amount else True
                    else:
                        n = amount % 32
                        value = ((x >> n) | (x << (32 - n))) & 0xffffffff
                        carry = bool(value >> 31) if amount else True
                    self.assertEqual((regs[0], flags[2], flags[3], returned), (value, carry, True, True))

    def test_constant_shifts(self):
        cases = [('0008', [0, 0x80000001], (True, False, True, True), 0x80000001, True),
                 ('0048', [0, 0x80000001], (False, False, False, True), 2, True),
                 ('0808', [0, 0x80000001], (False, False, False, True), 0, True),
                 ('1008', [0, 0x80000001], (False, False, False, True), 0xffffffff, True),
                 ('17c8', [0, 0x7fffffff], (False, False, True, True), 0, True)]
        for word, inputs, before, result, carry in cases:
            with self.subTest(word=word):
                regs, flags, returned = self.run_arm([word], inputs, before)
                self.assertEqual((regs[0], flags[2], flags[3], returned), (result, carry, before[3], True))

    def test_comparisons_preserve_registers(self):
        cases = [('4288', [0, 1], [True, False, False, False]),
                 ('2805', [5], [False, True, True, False]),
                 ('42c8', [0xffffffff, 1], [False, True, True, False]),
                 ('4208', [1, 2], [False, True, True, True]),
                 ('4588', [0, 0], [False, True, True, False])]
        for word, inputs, expected in cases:
            if word == '4588':
                inputs = [0, 0] + [0] * 6 + [0]
            with self.subTest(word=word):
                regs, flags, returned = self.run_arm([word], inputs, (False, False, True, True))
                self.assertEqual(regs[:len(inputs)], inputs)
                self.assertEqual((flags, returned), (expected, True))
        for word in ('4508', '4578', '4587'):
            with self.assertRaises(ValueError):
                self.run_arm([word], [0, 0])

    def test_high_register_move_and_add(self):
        initial = [0x10000000 * i + 0x13 for i in range(15)]
        cases = [('4640', 0, initial[8]), ('4688', 8, initial[1]), ('46e6', 14, initial[12]),
                 ('4685', 13, initial[0] & 0xfffffffc), ('466f', 7, initial[13]), ('4611', 1, initial[2]),
                 ('44d2', 10, initial[10] * 2 & 0xffffffff), ('44f5', 13, (initial[13] + initial[14]) & 0xfffffffc),
                 ('446d', 5, (initial[5] + initial[13]) & 0xffffffff), ('4408', 0, initial[0] + initial[1]),
                 ('46c0', 8, initial[8]), ('bf00', 0, initial[0])]
        flags = [True, False, True, False]
        for word, changed, value in cases:
            with self.subTest(word=word):
                regs = [evidence.num(v) for v in initial]
                out, fs, _, _ = evidence.arm_execute([word, '4770'], regs, list(map(z3.BoolVal, flags)))
                expected = initial[:]
                expected[changed] = value
                self.assertEqual([z3.simplify(v).as_long() for v in out], expected)
                self.assertEqual([z3.is_true(z3.simplify(f)) for f in fs], flags)
        for word in ('4678', '4687', '46f7', '4478', '4487', '44ff', 'bf10'):
            with self.assertRaises(ValueError):
                evidence.arm_execute([word, '4770'], [evidence.num(0)] * 15, [z3.BoolVal(False)] * 4)

    def test_return_to_a_written_link_register(self):
        regs = [evidence.num(0)] * 14 + [evidence.num(2)]
        regs[0] = evidence.num(0x101)
        _, _, returned, target = evidence.arm_execute(['4686', '4770'], regs, [z3.BoolVal(False)] * 4)
        self.assertTrue(z3.is_true(z3.simplify(returned)))
        self.assertEqual(z3.simplify(target).as_long(), 0x100)

    def test_unknown_instruction_and_missing_return_are_errors(self):
        for words in (['be00'], ['2000']):
            with self.assertRaises(ValueError):
                evidence.arm_execute(words, [evidence.num(0)] * 15, [z3.BoolVal(False)] * 4)

    def test_loads_from_the_code(self):
        start = [evidence.num(0)] * 14 + [evidence.num(1)]
        cases = [
            # the word behind `bx lr`, its lowest byte first
            (['4800', '4770', '5678', '1234'], 0, 0x12345678),
            # two bytes behind a multiple of four the load reads from the same word as at the multiple
            (['bf00', '4800', '4770', '5678', '1234'], 0, 0x56784770),
            (['bf00', 'bf00', '4800', '4770', '5678', '1234'], 0, 0x12345678),
            # `ldr r7, [pc, #4]` reads the last word
            (['4f01', '4770', '0000', '0000', 'cdef', '89ab'], 7, 0x89abcdef),
        ]
        for words, register, value in cases:
            with self.subTest(words=words):
                out, fs, returned, _ = evidence.arm_execute(words, start, [z3.BoolVal(True)] * 4, 4)
                self.assertEqual(z3.simplify(out[register]).as_long(), value)
                self.assertTrue(all(z3.is_true(z3.simplify(f)) for f in fs))
                self.assertTrue(z3.is_true(z3.simplify(returned)))
        for words, align in ((['4800', '4770', '5678', '1234'], None), (['4800', '4770', '5678'], 4),
                             (['4801', '4770', '5678', '1234'], 4)):
            with self.subTest(words=words, align=align), self.assertRaises(ValueError):
                evidence.arm_execute(words, start, [z3.BoolVal(False)] * 4, align)

    def test_arm_branch_back(self):
        # `movs r1, #3; adds r0, r0, r2; subs r1, #1; bne` back to the sum
        regs, _, returned = self.run_arm(['2103', '1880', '3901', 'd1fc'], [10, 0, 5])
        self.assertTrue(returned)
        self.assertEqual(regs[:3], [25, 0, 5])
        # the same loop with any number of rounds
        with self.assertRaisesRegex(ValueError, 'some inputs take'):
            evidence.arm_execute(['1880', '3901', 'd1fc', '4770'], [z3.BitVec('r%d' % i, 32) for i in range(15)],
                                 [z3.BoolVal(False)] * 4)

    def test_even_link_register_cannot_return(self):
        _, _, returned, _ = evidence.arm_execute(['4770'], [evidence.num(0)] * 15, [z3.BoolVal(False)] * 4)
        self.assertTrue(z3.is_false(z3.simplify(returned)))


class RiscVEvidenceTest(unittest.TestCase):
    def value(self, funct3, a, b):
        word = (1 << 25) | (11 << 20) | (10 << 15) | (funct3 << 12) | (10 << 7) | 0x33
        regs = [evidence.num(0)] * 32
        regs[10], regs[11] = evidence.num(a), evidence.num(b)
        exits = evidence.execute([f'{word:08x}', '00008067'], regs)
        return z3.simplify(exits[0][1][10]).as_long()

    def test_multiply_divide(self):
        cases = [(0, 0xffffffff, 2, 0xfffffffe), (1, 0xffffffff, 2, 0xffffffff),
                 (2, 0xffffffff, 0xffffffff, 0xffffffff), (3, 0xffffffff, 0xffffffff, 0xfffffffe),
                 (4, 0xfffffff9, 2, 0xfffffffd), (5, 0xffffffff, 2, 0x7fffffff),
                 (6, 0xfffffff9, 2, 0xffffffff), (7, 0xffffffff, 2, 1)]
        for f, a, b, expected in cases:
            with self.subTest(funct3=f):
                self.assertEqual(self.value(f, a, b), expected)
        for f in (4, 5): self.assertEqual(self.value(f, 0x80000000, 0), 0xffffffff)
        for f in (6, 7): self.assertEqual(self.value(f, 0x80000000, 0), 0x80000000)
        self.assertEqual(self.value(4, 0x80000000, 0xffffffff), 0x80000000)
        self.assertEqual(self.value(6, 0x80000000, 0xffffffff), 0)

    def test_halfwords_against_objdump(self):
        """`expand` gives for every halfword the instruction that objdump prints, or refuses it."""
        refused, register, constant, lui, ret, branch, jump, load, store = range(9)  # as in tools/model_check.py
        operations = [(0, 0), (32, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (32, 5), (0, 6), (0, 7)]
        recorded = {}
        data = Path(__file__).resolve().parent.parent / 'Tests/data/halves.txt'
        for line in data.read_text().splitlines():
            half, *meaning = map(int, line.split())
            recorded[half] = meaning
        seen = 0
        for half in range(2**16):
            kind, op, rd, rs1, last = recorded.get(half, (refused, 0, 0, 0, 0))
            if kind in (refused, load, store):
                with self.assertRaisesRegex(ValueError, f'{half:04x}'):
                    exhaustive.expand(half)
                continue
            seen += 1
            w = exhaustive.expand(half)
            exhaustive.validate(w)
            fields = (w >> 7 & 31, w >> 15 & 31, w >> 20 & 31, (w >> 25, w >> 12 & 7))
            if kind in (register, constant):
                f7, f3 = operations[op]
                self.assertEqual(w & 127, 0x33 if kind == register else 0x13)
                self.assertEqual((*fields[:2], fields[3][1]), (rd, rs1, f3))
                if kind == register or f3 in (1, 5):
                    self.assertEqual((fields[2], fields[3][0]), (last, f7))
                else:
                    self.assertEqual((w >> 20) - (w >> 31 << 12), last - (last >> 31 << 32))
            elif kind == lui:
                self.assertEqual((w & 127, fields[0], w & 0xfffff000), (0x37, rd, last))
            elif kind == ret:
                self.assertEqual(w, 0x8067)
            elif kind == branch:
                offset = last >> 5
                self.assertEqual((w & 127, fields[1], fields[2], fields[3][1]), (0x63, rs1, last & 31, op))
                self.assertEqual(exhaustive.branch_offset(w), offset - (offset >> 31 << 32))
            else:
                self.assertEqual((kind, w & 0xfff), (jump, 0x6f))
                self.assertEqual(exhaustive.jump_offset(w), last - (last >> 31 << 32))
        self.assertEqual(seen, 18585)

    def test_branches_over_both_sizes(self):
        def result(code, a0):
            regs = [evidence.num(0)] * 32
            regs[10] = evidence.num(a0)
            exits = evidence.execute(code, regs)
            taken = [r for condition, r in exits if z3.is_true(z3.simplify(condition))]
            return z3.simplify(taken[0][10]).as_long()
        # `beqz a0, .+6` over a 32-bit `addi a0, a0, 1`, and over two 16-bit instructions
        self.assertEqual([result(['c119', '00150513', '050d', '8082'], x) for x in (0, 1)], [3, 5])
        self.assertEqual([result(['c119', '0505', '050d', '8082'], x) for x in (0, 1)], [0, 5])
        # `.+4` is the middle of the 32-bit instruction
        with self.assertRaisesRegex(ValueError, 'leads to byte 4, where no instruction starts'):
            result(['c111', '00150513', '050d', '8082'], 0)

    def test_conditions(self):
        cases = [({'below': '7'}, [0, 6], [7, 0x80000000]), ({'equals': '7'}, [7], [0, 6, 8]),
                 ({'multipleOf': 1}, [0, 1, 0xffffffff], []),
                 ({'multipleOf': 4}, [0, 4, 0xfffffffc], [1, 2, 3, 0xffffffff]),
                 ({'multipleOf': 0x80000000}, [0, 0x80000000], [0x40000000, 0x80000001]),
                 ({'signed': 8}, [0, 127, 0xffffff80, 0xffffffff], [128, 0xffffff7f, 0x100, 0x80000000]),
                 ({'signed': 16}, [128, 32767, 0xffff8000, 0xffffffff], [32768, 0xffff7fff, 0x80000000])]
        for name, register in evidence.NAMES.items():
            for condition, meeting, breaking in cases:
                for value in meeting + breaking:
                    with self.subTest(name=name, condition=condition, value=value):
                        regs = [evidence.num(1)] * 32
                        regs[register] = evidence.num(value)
                        met = z3.simplify(evidence.meets({'register': name, **condition}, regs))
                        self.assertTrue(z3.is_true(met) if value in meeting else z3.is_false(met))

    def test_parts_that_are_apart(self):
        """Against sets of all bytes in the one part and in the other."""
        distances = [0, 1, 3, 4, 5, 7, 8, 9, 2**31, 2**32 - 9, 2**32 - 8, 2**32 - 5, 2**32 - 4, 2**32 - 1]
        seen = set()
        for distance, base, *sizes in itertools.product(distances, (0, 0x1000, 0xfffffffd), (1, 4, 8), (1, 4, 8)):
            starts = [base, (base + distance) % 2**32]
            one, other = ({(start + i) % 2**32 for i in range(size)} for start, size in zip(starts, sizes))
            memory = [{'name': 'one', 'at': 'a0', 'bytes': sizes[0]},
                      {'name': 'other', 'at': 'a1', 'offset': -16, 'bytes': sizes[1]}]
            regs = [evidence.num(0)] * 33
            regs[10], regs[11] = evidence.num(starts[0]), evidence.num(starts[1] + 16)
            for names in (['one', 'other'], ['other', 'one']):
                with self.subTest(starts=starts, sizes=sizes, names=names):
                    met = z3.simplify(evidence.meets({'apart': names}, regs, memory))
                    self.assertTrue(z3.is_false(met) if one & other else z3.is_true(met))
            seen.add(bool(one & other))
        self.assertEqual(seen, {False, True})
        memory = [{'name': 'all', 'at': 'a0', 'bytes': 2**32}, {'name': 'byte', 'at': 'a1', 'bytes': 1}]
        self.assertTrue(z3.is_false(z3.simplify(evidence.meets({'apart': ['all', 'byte']}, regs, memory))))

    def test_loads_and_stores(self):
        """`op a2, 4(a0)` behind `op a1, 4(a0)`, against the bytes that the manual says."""
        store = lambda f3: f'{11 << 20 | 10 << 15 | f3 << 12 | 4 << 7 | 0x23:08x}'
        load = lambda f3: f'{4 << 20 | 10 << 15 | f3 << 12 | 12 << 7 | 0x03:08x}'
        at_first, value = [0x11, 0x92, 0x33, 0x84], 0xd5c6b7a8
        for size in (1, 2, 4):
            held = list(value.to_bytes(4, 'little')[:size]) + at_first[size:]
            for f3, width, signed in [(0, 1, True), (1, 2, True), (2, 4, False), (4, 1, False), (5, 2, False)]:
                with self.subTest(stored=size, loaded=f3):
                    regs = [evidence.num(0)] * 32 + [z3.K(z3.BitVecSort(32), z3.BitVecVal(0, 8))]
                    regs[10], regs[11] = evidence.num(0xfffffffe), evidence.num(value)  # so the address is 2
                    for i, byte in enumerate(at_first):
                        regs[-1] = z3.Store(regs[-1], evidence.num(2 + i), z3.BitVecVal(byte, 8))
                    uses = []
                    exits = evidence.execute([store({1: 0, 2: 1, 4: 2}[size]), load(f3), '00008067'], regs, uses=uses)
                    self.assertEqual(z3.simplify(exits[0][1][12]).as_long(),
                                     int.from_bytes(held[:width], 'little', signed=signed) & 0xffffffff)
                    self.assertEqual([(z3.simplify(address).as_long(), n, stores) for _, address, n, stores in uses],
                                     [(2, size, True), (2, width, False)])
        for word in (store(0), store(2), load(0), load(2)):  # without a list for the accesses
            with self.assertRaisesRegex(ValueError, word):
                evidence.execute([word, '00008067'], [evidence.num(0)] * 32)
        for word in (store(3), load(3), load(6)):
            with self.assertRaisesRegex(ValueError, word):
                evidence.execute([word, '00008067'], [evidence.num(0)] * 33, uses=[])

    def test_a_store_that_may_reach_what_is_loaded(self):
        """`sw a2, 0(a0)`, `sw a3, 0(a1)` and `lw a4, 0(a0)`, with and without knowing that the words are apart."""
        regs = [evidence.num(0)] + [z3.BitVec(f'r{i}', 32) for i in range(1, 32)]
        regs.append(z3.Array('memory', z3.BitVecSort(32), z3.BitVecSort(8)))
        words = [{'name': name, 'at': name, 'bytes': 4} for name in ('a0', 'a1')]
        apart = evidence.meets({'apart': ['a0', 'a1']}, regs, words)

        def loaded(given):
            code = ['00c52023', '00d5a023', '00052703', '00008067']
            [(_, at_end)] = evidence.execute(code, regs, uses=[], given=given)
            return at_end[14]

        def follows(given, statement):
            solver = z3.Solver()
            solver.add(given, z3.Not(statement))
            return solver.check() == z3.unsat
        self.assertTrue(follows(apart, loaded(apart) == regs[12]))
        for value in (loaded(z3.BoolVal(True)), loaded(regs[10] == regs[11])):
            self.assertTrue(follows(apart, value == regs[12]))
            self.assertTrue(follows(regs[10] == regs[11], value == regs[13]))
            both = z3.Concat(z3.Extract(15, 0, regs[13]), z3.Extract(15, 0, regs[12]))
            self.assertTrue(follows(regs[11] == regs[10] + 2, value == both))

    def test_memory_of_a_claim(self):
        part = lambda at, offset, size, access: {'at': at, 'offset': offset, 'bytes': size, 'access': access}
        claim = {'memory': [part('a0', 0, 8, 'read'), part('a0', '0x10', 4, 'write'), part('sp', -8, 8, 'scratch')]}
        regs = [evidence.num(0)] * 33
        regs[10], regs[2] = evidence.num(0x1000), evidence.num(0x2000)
        true = lambda term: z3.is_true(z3.simplify(term))
        use = lambda address, size, store: true(evidence.may_use(claim, regs, evidence.num(address), size, store))
        for address, size, load, store in [
                (0x1000, 4, True, False), (0x1004, 4, True, False), (0x1008, 4, False, False),
                (0x1002, 4, False, False), (0x1002, 2, True, False), (0x1007, 1, True, False),
                (0xfff, 1, False, False), (0x1010, 4, True, True), (0x100c, 4, False, False),
                (0x1ff8, 4, True, True), (0x1ffc, 4, True, True), (0x2000, 4, False, False)]:
            with self.subTest(address=address, size=size):
                self.assertEqual((use(address, size, False), use(address, size, True)), (load, store))
        change = lambda address: true(evidence.may_change(claim, regs, evidence.num(address)))
        self.assertEqual([change(address) for address in (0x1000, 0x1010, 0x1ff7, 0x1ff8, 0x1fff, 0x2000)],
                         [False, False, False, True, True, False])
        regs[2] = evidence.num(0x1008)  # now the parts at `a0` and at `sp` are the same bytes, and those count
        self.assertFalse(change(0x1000) or change(0x1007))
        everything = {'memory': [part('a0', 0, 2**32, 'write')]}
        self.assertTrue(all(true(evidence.may_use(everything, regs, evidence.num(address), 4, True))
                            for address in (0, 0xffc, 0x1000, 0xfffffffc)))

    def test_allowed_inputs_of_a_claim(self):
        below = lambda register, value: {'register': register, 'below': value}
        multiple = lambda register, value: {'register': register, 'multipleOf': value}
        for conditions, inputs in [([], range(2**32)), ([below('a0', '0x100')], range(256)),
                                   ([below('a0', '7'), below('a0', '0x100')], range(7)),
                                   ([multiple('a0', 4)], range(0, 2**32, 4)),
                                   ([multiple('a0', 8), below('a0', '17'), multiple('a0', 2)], [0, 8, 16])]:
            allowed = exhaustive.allowed({'assume': conditions})
            self.assertEqual((len(allowed), allowed[0], allowed[-1]), (len(inputs), inputs[0], inputs[-1]))
        small = lambda bits: {'register': 'a0', 'signed': bits}
        for conditions, inputs in [([small(8)], range(-128, 128)), ([small(16), small(8)], range(-128, 128))]:
            self.assertEqual(exhaustive.allowed({'assume': conditions}), inputs)
        for condition in (below('a1', '7'), {'register': 'a1', 'signed': 8}, multiple('a1', 4), {'register': 'a0', 'equals': '7'},
                          {'apart': ['p', 'q']}):
            with self.assertRaisesRegex(ValueError, 'unsupported condition'):
                exhaustive.allowed({'assume': [condition]})

    def test_calls_of_a_claim(self):
        """Pairs that do the same, and changes of single instructions after which they do not."""
        for name, changes, same in [
                ('call-as-a-jump', {}, True),
                ('call-as-a-jump', {'00151513': '00251513'}, False),  # another argument
                ('calls-optimization-levels', {}, True),
                # the first answer in t1, which the second call may change
                ('calls-optimization-levels', {'00050493': '00050313', '00048513': '00030513'}, False),
                ('calls-optimization-levels', {'01412483': '01812483'}, False),  # s1 is not what it was
                ('calls-optimization-levels', {'00a40533': '00a00533'}, False),  # another result
                ('calls-in-a-loop', {}, True),
                ('calls-in-a-loop', {'00a00913': '00900913'}, False),  # at most nine rounds
                ('calls-in-a-loop', {'00a00913': '00b00913'}, False),  # at most eleven
                ('calls-in-a-loop', {'00051663': '00050663'}, False),  # goes on after another answer than 0
                ('calls-in-a-loop', {'00051663': '00055663'}, False)]:  # and only after a negative one
            with self.subTest(name=name, changes=changes):
                claim = json.loads((evidence.ROOT / name / 'claim.json').read_text())
                for side in ('left', 'right') if name == 'call-as-a-jump' else ('right',):
                    for piece in claim[side]:
                        words = [changes.get(word, word) for word in piece['code']]
                        changed = {**claim, side: [{**piece, 'code': words}]}
                        if words != piece['code'] or same:
                            self.assertEqual(evidence.same_calls(changed, 60), same)
        claim = json.loads((evidence.ROOT / 'call-as-a-jump' / 'claim.json').read_text())
        code = claim['left'][0]['code']
        code[code.index('00c12083')] = '00812083'  # another word than the address to return to
        with self.assertRaisesRegex(AssertionError, 'a jump to an address that is not known'):
            evidence.same_calls(claim, 60)

    def test_calls_with_memory(self):
        """The example with memory at a call, and changes of the code and of the descriptions."""
        text = (evidence.ROOT / 'calls-with-memory' / 'claim.json').read_text()
        self.assertTrue(evidence.same_calls(json.loads(text), 60))
        for label, side, changes in [('another number in the variable', 'right', {'00159593': '00259593'}),
                                     ('the variable from before the call', 'right', {'00c12503': '00058513'}),
                                     ('another word of the caller', 'right', {'00042783': '00442783'}),
                                     ('a store to another word', 'left', {'00e7a023': '00e7a223'})]:
            with self.subTest(label=label):
                claim = json.loads(text)
                [piece] = claim[side]
                piece['code'] = [changes.get(word, word) for word in piece['code']]
                self.assertNotEqual(claim, json.loads(text))
                self.assertFalse(evidence.same_calls(claim, 60))
        for label, part, change, same in [
                ('a variable that limit only reads', 0, {'access': 'read'}, True),
                ('a variable that limit fills', 0, {'access': 'fill'}, True),
                ('a variable in which limit leaves something', 0, {'access': 'scratch'}, False),
                ('account behind limit, which writes to it', 1, {'access': 'write'}, True),
                ('a word of account that limit does not get', 1, {'bytes': 4}, False)]:
            with self.subTest(label=label):
                claim = json.loads(text)
                claim['calls'][0]['memory'][part].update(change)
                self.assertEqual(evidence.same_calls(claim, 60), same)
        for change, reason in [({'stack': 64}, 'too little stack'), ({'assume': []}, 'no multiple of the size'),
                               ({'memory': []}, 'not in the memory'), ({'arguments': ['a1']}, 'at two addresses')]:
            with self.subTest(reason=reason):
                claim = json.loads(text)
                claim['function'].update(change)
                with self.assertRaisesRegex(AssertionError, reason):
                    evidence.same_calls(claim, 60)
        claim = json.loads(text)
        claim['function']['memory'][0]['access'] = 'read'
        with self.assertRaisesRegex(AssertionError, 'memory of others'):
            evidence.same_calls(claim, 60)
        claim = json.loads(text)
        claim['function']['memory'].append({'name': 'other', 'at': 'a1', 'bytes': 4, 'access': 'write'})
        with self.assertRaisesRegex(AssertionError, 'perhaps share a byte'):
            evidence.same_calls(claim, 60)

    def test_runs_with_memory(self):
        """Where two runs with the same answers differ, for parts of memory in the stack."""
        claim = json.loads((evidence.ROOT / 'calls-with-memory' / 'claim.json').read_text())
        inputs = {10: 0x200, 11: 3}
        find = lambda claim: evidence.first_difference(
            claim, *[evidence.run_side(claim, side, inputs, [5]) for side in ('left', 'right')])
        self.assertIsNone(find(claim))
        [piece] = claim['right']
        code = piece['code']
        piece['code'] = [{'00159593': '00259593'}.get(word, word) for word in code]  # another number in the variable
        self.assertEqual(find(claim), 'at call 1 of limit the memory that it reads differs')
        claim['calls'][0]['memory'][0]['access'] = 'fill'  # now limit does not see it, and writes its own there
        self.assertIsNone(find(claim))
        piece['code'] = [{'00c12503': '00700513'}.get(word, word) for word in code]  # a number that limit did not write
        self.assertIn('at the end x10', find(claim))

    def test_unknown_example_names(self):
        for script in ('evidence.py', 'exhaustive.py'):
            result = subprocess.run([sys.executable, str(Path(__file__).with_name(script)), 'not-an-example'],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('unknown example', result.stderr)

    def test_unknown_bits_are_refused(self):
        for word in ('02000033', '40001013', 'ffffffff'):
            with self.subTest(word=word):
                with self.assertRaisesRegex(ValueError, word):
                    exhaustive.translate([word], 'f')
        with self.assertRaisesRegex(ValueError, '40001013'):
            evidence.execute(['40001013'], [evidence.num(0)] * 32)


if __name__ == '__main__':
    unittest.main()
